/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeQuadraticBump
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensitySmoothness

/-! # A common chart Jacobian ceiling -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Tensor.Coordinates
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A dimensional bound obtained by expanding the Gram determinant. -/
def nativeGramCeiling (n : ℕ) : ℝ :=
  Real.sqrt ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * 6 ^ n)

/-- Normalize only at the origin and in one reference metric.
The neighborhood is chosen before the comparison metric. -/
def nativeGramJacobianContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ κ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞, 0 ∈ κ.source →
    (∀ i, paramGramMatrix g κ 0 i i = 1) →
    ∀ᶠ u in 𝓝 (0 : E), ∀ l : SmoothRiemannianMetric I M,
      (∀ v : TangentSpace I (κ u), l.inner (κ u) v v ≤ 3 * g.inner (κ u) v v) →
      paramDensity l κ u ≤ nativeGramCeiling (Module.finrank ℝ E)

open scoped Matrix.Norms.Elementwise
open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit

private lemma det_ceiling {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, |A i j| ≤ 6) :
    Real.sqrt A.det ≤ nativeGramCeiling n := by
  apply Real.sqrt_le_sqrt
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (6 : ℝ) ^ n := by
      refine Finset.sum_le_sum ?_
      intro σ _
      have he : |∏ i, A (σ i) i| ≤ 6 ^ n := by
        rw [Finset.abs_prod]
        simpa using Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => h (σ i) i)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hu | hu
      · simpa only [hu, one_smul] using (le_abs_self _).trans he
      · simpa only [hu, Units.smul_def, Units.val_neg, Units.val_one,
          neg_smul, one_smul] using (neg_le_abs _).trans he
    _ = _ := by simp

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma gram_entries (g : SmoothRiemannianMetric I M) (κ : E → M) (u : E)
    (hd : ∀ i, paramGramMatrix g κ u i i ≤ 6) :
    ∀ i j, |paramGramMatrix g κ u i j| ≤ 6 := by
  intro i j
  let w := fun i => mfderiv 𝓘(ℝ, E) I κ u (chartModelBasis E i)
  have hp := pointwise_quadratic g (κ u) (w i) (w j) 1 1 one_pos
  have hn := pointwise_quadratic g (κ u) (w i) (w j) 1 (-1) one_pos
  have hi : g.inner (κ u) (w i) (w i) ≤ 6 := hd i
  have hj : g.inner (κ u) (w j) (w j) ≤ 6 := hd j
  change |g.inner (κ u) (w i) (w j)| ≤ 6
  rw [abs_le]
  constructor <;> linarith only [hi, hj, hp, hn]

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- A single reference metric bounds all admissible chart densities nearby. -/
theorem native_gram_jacobian (g : SmoothRiemannianMetric I M) :
    nativeGramJacobianContract g := by
  intro κ h₀ hd
  let ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := κ.toPartialEquiv
      open_source := κ.open_source
      open_target := κ.open_target
      contMDiffOn_toFun := κ.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := κ.contMDiffOn_invFun.of_le (by simp) }
  have hc : ContinuousAt (paramGramMatrix g κ) 0 :=
    (contDiffOn_paramGramMatrix g ψ (n := 0) κ.open_source (Subset.refl _)
      (by simpa only [WithTop.coe_zero, zero_add] using ψ.contMDiffOn_toFun)).continuousOn
        |>.continuousAt (κ.open_source.mem_nhds h₀)
  have hdiag : ∀ᶠ u in 𝓝 (0 : E), ∀ i, paramGramMatrix g κ u i i < 2 := by
    rw [Filter.eventually_all]
    intro i
    have hm : ContinuousAt (fun u => paramGramMatrix g κ u i i) 0 :=
      (continuous_apply_apply i i).continuousAt.comp hc
    exact hm.eventually (gt_mem_nhds (by change paramGramMatrix g κ 0 i i < 2; rw [hd]; norm_num))
  filter_upwards [hdiag] with u hu
  intro l hl
  apply det_ceiling
  apply gram_entries
  intro i
  apply le_trans (hl _)
  exact (mul_le_mul_of_nonneg_left (hu i).le (by norm_num : (0 : ℝ) ≤ 3)).trans (by norm_num)

end DifferentialGeometry.PDE.RicciFlow
end
