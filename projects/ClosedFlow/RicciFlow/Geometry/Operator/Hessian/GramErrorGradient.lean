/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.GradientPairing
import RicciFlow.Geometry.Operator.Gradient.Affine
import RicciFlow.Geometry.Metric.VectorFiniteSum
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Gradient of the squared Gram error

The actual squared gradient-Gram error has gradient controlled by the sum of
all Hessian norms wherever the total absolute Gram error is at most one half.
This supplies the differential estimate in Bamler III, arXiv:2009.03243v2,
`Lem_lower_bound_WW`, `eq_nab_eta2`, with the missing Hessian sum explicit.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sqrt_normGradSq_sum_sq_le {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) (a : ι → M → ℝ) (x : M)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ) (a i) x) :
    Real.sqrt (normGradSqFun g (fun q => ∑ i, (a i q) ^ 2) x) ≤
      ∑ i, 2 * |a i x| * Real.sqrt (normGradSqFun g (a i) x) := by
  classical
  have he : (fun q => ∑ i, (a i q) ^ 2) = ∑ i, (fun q => (a i q) ^ 2) := by
    ext q
    simp only [Finset.sum_apply]
  have hd : gradientFun g (fun q => ∑ i, (a i q) ^ 2) x =
      ∑ i, (2 * a i x) • gradientFun g (a i) x := by
    rw [he, gradientFun_sum g Finset.univ (f := fun i q => (a i q) ^ 2)
      (fun i _ => (ha i).pow 2)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Nat.reduceAdd, Nat.cast_ofNat, pow_one] using gradientFun_pow g (n := 1) (ha i)
  change Real.sqrt (g.inner x (gradientFun g (fun q => ∑ i, (a i q) ^ 2) x)
    (gradientFun g (fun q => ∑ i, (a i q) ^ 2) x)) ≤
      ∑ i, 2 * |a i x| * Real.sqrt
        (g.inner x (gradientFun g (a i) x) (gradientFun g (a i) x))
  rw [hd]
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
    g.sqrt_inner_sum_smul_le x Finset.univ (fun i => 2 * a i x)
      (fun i => gradientFun g (a i) x)

variable [T2Space M] [I.Boundaryless]

/-- Small total Gram error controls the gradient of the actual squared error by
all Hessian norms. The coordinate family may have any size, including zero. -/
theorem sqrt_normGradSq_squared_gram_error_le {k : ℕ}
    (g : SmoothRiemannianMetric I M) (y : Fin k → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) (x : M)
    (hgram : (∑ i, ∑ j, |g.inner x (gradientFun g (y i) x)
      (gradientFun g (y j) x) - (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ)) :
    Real.sqrt (normGradSqFun g (fun q => ∑ i, ∑ j,
      (g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
        (if i = j then 1 else 0)) ^ 2) x) ≤
      4 * ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) := by
  classical
  let A := fun i j q => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
    (if i = j then 1 else 0)
  let Hn := fun i => Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x))
  let L := ∑ i, ∑ j, |A i j x|
  have hH (i) : 0 ≤ Hn i := Real.sqrt_nonneg _
  have hL : L ≤ 1 / 2 := hgram
  have hentry (i j) : |A i j x| ≤ L :=
    (Finset.single_le_sum (fun a _ => abs_nonneg (A i a x)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (A a b x))
        (Finset.mem_univ i))
  have hQ (i) : normGradSqFun g (y i) x ≤ 2 := by
    have hh := (le_abs_self (A i i x)).trans ((hentry i i).trans hL)
    change g.inner x (gradientFun g (y i) x) (gradientFun g (y i) x) ≤ 2
    simp only [A, ite_true] at hh
    linarith
  have hG (i j) : ContMDiff I 𝓘(ℝ) ∞
      (fun q => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)) := by
    let V (a : Fin k) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨gradientFun g (y a), gradientFun_smooth g (hy a)⟩
    exact contMDiff_g_inner_of_smooth_sections g (V i) (V j)
  have hA (i j) : ContMDiff I 𝓘(ℝ) ∞ (A i j) := (hG i j).sub contMDiff_const
  have hpair (i j) : Real.sqrt (normGradSqFun g (A i j) x) ≤ 2 * (Hn i + Hn j) := by
    change Real.sqrt (normGradSqFun g
      (fun q => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
        (if i = j then 1 else 0)) x) ≤ _
    rw [normGradSqFun_sub_const g ((hG i j).mdifferentiable (by simp) x)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hi := normSq0S_nonneg g x 2 (hessTensorAt g (y i) x)
    have hj := normSq0S_nonneg g x 2 (hessTensorAt g (y j) x)
    have h₁ := mul_le_mul_of_nonneg_left (hQ j) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hi)
    have h₂ := mul_le_mul_of_nonneg_left (hQ i) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hj)
    have hb := normGradSq_gradient_pairing_le g (hy i) (hy j) x
    have hsi : Hn i ^ 2 = normSq0S g x 2 (hessTensorAt g (y i) x) := Real.sq_sqrt hi
    have hsj : Hn j ^ 2 = normSq0S g x 2 (hessTensorAt g (y j) x) := Real.sq_sqrt hj
    nlinarith only [h₁, h₂, hb, hsi, hsj, mul_nonneg (hH i) (hH j)]
  have hs (i) : Hn i ≤ ∑ j, Hn j := Finset.single_le_sum (fun j _ => hH j) (Finset.mem_univ i)
  have hS : 0 ≤ ∑ i, Hn i := Finset.sum_nonneg fun i _ => hH i
  have hgrad := sqrt_normGradSq_sum_sq_le g (fun ij : Fin k × Fin k => A ij.1 ij.2) x
    (fun ij => (hA ij.1 ij.2).mdifferentiable (by simp) x)
  simp only [Fintype.sum_prod_type] at hgrad
  calc
    _ ≤ ∑ i, ∑ j, 2 * |A i j x| * Real.sqrt (normGradSqFun g (A i j) x) := hgrad
    _ ≤ ∑ i, ∑ j, 2 * |A i j x| * (2 * (Hn i + Hn j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hpair i j) (by positivity)
    _ ≤ ∑ i, ∑ j, 8 * |A i j x| * (∑ a, Hn a) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hh := mul_le_mul_of_nonneg_left (add_le_add (hs i) (hs j))
        (show 0 ≤ 4 * |A i j x| by positivity)
      nlinarith only [hh]
    _ = 8 * L * (∑ i, Hn i) := by
      simp only [L, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ 4 * (∑ i, Hn i) := by
      have hh := mul_le_mul_of_nonneg_right hL hS
      linarith
    _ = _ := rfl

end DifferentialGeometry.Geometry.Operator
