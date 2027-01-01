/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.Hadamard
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorNorm
import RicciFlow.CheegerNaber2015.Slicing.WedgeMeasure
import RicciFlow.CheegerNaber2015.Splitting.Component
import Mathlib.Analysis.Matrix.PosDef

/-!
# The top wedge compared with each prefix

A positive singular scale can be witnessed by any original prefix. The volume
of the full wedge is bounded by that prefix volume times the product of the
remaining length bounds. The estimate stays valid at all rank-loss points.
-/

noncomputable section

open Finset Set Matrix MeasureTheory

/-- A positive semidefinite real matrix with bounded diagonal has determinant
at most its leading principal determinant times the diagonal bound raised to
the number of remaining indices. -/
theorem Matrix.PosSemidef.det_le_prefix_det_mul_pow {l m : ℕ}
    {G : Matrix (Fin (l + m)) (Fin (l + m)) ℝ} (hG : G.PosSemidef)
    {b : ℝ} (hb : 0 ≤ b) (hg : ∀ i, G i i ≤ b) :
    G.det ≤ (G.submatrix (Fin.castAdd m) (Fin.castAdd m)).det * b ^ m := by
  classical
  by_cases hzero : G.det = 0
  · rw [hzero]
    exact mul_nonneg (hG.submatrix _).det_nonneg (pow_nonneg hb _)
  obtain ⟨A, hAt, _, hAd, hA⟩ :=
    (hG.posDef_iff_det_ne_zero.mpr hzero).exists_lower_triangular_normalization
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hAd.ne')
  let L := A⁻¹
  have hLt : L.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hAt
  have hLA : L * A = 1 := inv_mul_of_invertible A
  have hLL : L * L.transpose = G := by
    calc
      L * L.transpose = L * (A * G * A.transpose) * L.transpose := by rw [hA, mul_one]
      _ = (L * A) * G * (L * A).transpose := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = G := by rw [hLA, one_mul, transpose_one, mul_one]
  have hdiag (i) : L i i ^ 2 ≤ b := by
    apply le_trans _ (hg i)
    have he := congrArg (fun T : Matrix (Fin (l + m)) (Fin (l + m)) ℝ => T i i) hLL
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at he
    rw [← he]
    exact single_le_sum (fun j _ => sq_nonneg (L i j)) (mem_univ i)
  let p := Fin.castAdd m (n := l)
  let B := L.submatrix p p
  have hBt : B.IsLowerTriangular := fun i j hij => hLt (show p i < p j from hij)
  have hsub : G.submatrix p p = B * B.transpose := by
    ext i j
    rw [← hLL]
    change (∑ a : Fin (l + m), L (p i) a * L (p j) a) =
      ∑ a : Fin l, L (p i) (p a) * L (p j) (p a)
    apply Fin.sum_trunc
    intro z
    have hlt : p i < Fin.natAdd l z := by change i.val < l + z.val; omega
    have hz : L (p i) (Fin.natAdd l z) = 0 := hLt hlt
    rw [hz, zero_mul]
  have hprefix : (G.submatrix p p).det = ∏ i, L (p i) (p i) ^ 2 := by
    rw [hsub, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_of_isLowerTriangular _ hBt,
      Finset.prod_pow]
    rfl
  have htop : G.det = ∏ i, L i i ^ 2 := by
    rw [← hLL, Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_of_isLowerTriangular _ hLt,
      Finset.prod_pow]
  rw [htop, Fin.prod_univ_add, hprefix]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => sq_nonneg _)
  calc
    _ ≤ ∏ _ : Fin m, b := prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => hdiag _)
    _ = _ := by simp

/-- The full volume of an ordered tuple is bounded by each prefix volume
times the product bound for its remaining vectors. -/
theorem exteriorPower.norm_ιMulti_le_prefix_mul_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {l m : ℕ}
    (v : Fin (l + m) → E) {L : ℝ} (hL : 0 ≤ L) (hv : ∀ i, ‖v i‖ ≤ L) :
    ‖ιMulti ℝ (l + m) v‖ ≤ ‖ιMulti ℝ l (fun a => v (Fin.castAdd m a))‖ * L ^ m := by
  have hg := (Matrix.posSemidef_gram ℝ v).det_le_prefix_det_mul_pow (l := l) (m := m)
    (sq_nonneg L) (fun i => by simpa only [Matrix.gram_apply, real_inner_self_eq_norm_sq] using!
      (sq_le_sq₀ (norm_nonneg _) hL).mpr (hv i))
  have hp : (Matrix.gram ℝ v).submatrix (Fin.castAdd m) (Fin.castAdd m) =
      Matrix.gram ℝ (fun a => v (Fin.castAdd m a)) := rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (pow_nonneg hL m))).mp
  rw [hp, ← inner_ιMulti_self, ← inner_ιMulti_self, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hg
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm 2 m] using hg

open Manifold Bundle
open scoped Manifold ENNReal ContDiff

namespace DifferentialGeometry

open Geometry.Operator Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Each prefix of an ordered family of gradients dominates the full wedge
up to the remaining gradient factors. -/
theorem differentialWedgeNorm_le_prefix_mul_pow (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (j : Fin (k + 1)) (x : M) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L) :
    differentialWedgeNorm g u x ≤ prefixDifferentialWedgeNorm g u j x * L ^ (k - j.val) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  have hv (i) : ‖gradFun g (u i) x‖ ≤ L := by
    have hh : g.inner x (gradFun g (u i) x) (gradFun g (u i) x) = ‖gradFun g (u i) x‖ ^ 2 :=
      real_inner_self_eq_norm_sq (gradFun g (u i) x)
    simpa only [hh, Real.sqrt_sq (norm_nonneg _)] using hg i
  obtain ⟨l, hlt⟩ := j
  obtain ⟨m, rfl : k = l + m⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hlt)
  have ht := exteriorPower.norm_ιMulti_le_prefix_mul_pow (l := l) (m := m)
    (fun a => gradFun g (u a) x) hL hv
  have htop : ‖exteriorPower.ιMulti ℝ (l + m) (fun a => gradFun g (u a) x)‖ =
      differentialWedgeNorm g u x := norm_exterior_gradient_eq_norm_exterior_mfderiv g u x
  have hsub : ‖exteriorPower.ιMulti ℝ l (fun a => gradFun g (u (Fin.castAdd m a)) x)‖ =
      prefixDifferentialWedgeNorm g u ⟨l, hlt⟩ x :=
    norm_exterior_gradient_eq_norm_exterior_mfderiv g (fun a : Fin l => u (Fin.castAdd m a)) x
  rw [htop, hsub] at ht
  simpa only [Nat.add_sub_cancel_left] using ht

variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full wedge measure of a measurable set of a splitting map is bounded
by the positive-prefix measure there, uniformly over degrees. -/
theorem differentialWedgeMeasure_le_prefix_of_gradients_le_two
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ) (j : Fin (k + 1))
    {S : Set M} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2) :
    differentialWedgeMeasure g u S ≤ ENNReal.ofReal ((2 : ℝ) ^ k) *
      (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (prefixDifferentialWedgeNorm g u j x)) S := by
  rw [differentialWedgeMeasure, withDensity_apply _ hS, withDensity_apply _ hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hS
  intro x hx
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (differentialWedgeNorm_le_prefix_mul_pow g u j x (by norm_num) (h x hx)).trans
  rw [mul_comm ((2 : ℝ) ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (differentialWedgeNorm_nonneg _ _ _)

end DifferentialGeometry
