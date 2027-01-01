import Continuation.SignatureHodgePositivity.FormalAdjoint
import Continuation.SignatureHodgeRealization.Realization
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Positivity of the completed Hodge energy

The smooth geometric energy identity extends to the actual alternating H¹
range by density. No eigenvector regularity or harmonic existence is assumed.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual unshifted Hodge energy is nonnegative on the completed
alternating H¹ space. -/
theorem alternatingTensorH1_hodgeEnergy_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (tensorH1AlternatingProjection g 2).range) :
    0 ≤ ⟪u, u⟫ - ⟪alternatingTensorInclusion g 2 u, alternatingTensorInclusion g 2 u⟫ +
      ⟪alternatingL2TwoFormCurvaturePotential g (alternatingTensorInclusion g 2 u),
        alternatingTensorInclusion g 2 u⟫ := by
  refine (smoothFormToAlternatingH1_denseRange g 2).induction_on u ?_ ?_
  · apply isClosed_le continuous_const
    let j := alternatingTensorInclusion g 2
    exact ((continuous_id.inner continuous_id).sub (j.continuous.inner j.continuous)).add
      (((alternatingL2TwoFormCurvaturePotential g).continuous.comp
        j.continuous).inner j.continuous)
  · intro α
    have h := metricHodgeLaplacianTwoForm_weak g o α (smoothFormToAlternatingH1 g 2 α)
    rw [alternatingTensorInclusion_smoothFormToAlternatingH1, inner_add_left,
      smoothFormToAlternatingL2_inner, metricHodgeLaplacianTwoForm_energy] at h
    rw [alternatingTensorInclusion_smoothFormToAlternatingH1]
    have hp := metricFormL2Inner_self_nonneg g (metricCodifferentialTwoForm g o α)
    have hd := metricFormL2Inner_self_nonneg g (DifferentialForm.exteriorDerivative α)
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at h
    linarith

/-- The geometric Hodge energy gives the shifted-resolvent quadratic
bound, with the same canonical shift and actual alternating L² solution. -/
theorem twoFormCurvatureShiftedResolvent_hodge_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (f : (tensorL2AlternatingProjection g 2).range) :
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) *
      ⟪twoFormCurvatureShiftedResolvent g f, twoFormCurvatureShiftedResolvent g f⟫ ≤
      ⟪f, twoFormCurvatureShiftedResolvent g f⟫ := by
  have h := twoFormCurvatureShiftedSolution_spec g f (twoFormCurvatureShiftedSolution g f)
  have he := alternatingTensorH1_hodgeEnergy_nonneg g o (twoFormCurvatureShiftedSolution g f)
  change (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) *
      ⟪alternatingTensorInclusion g 2 (twoFormCurvatureShiftedSolution g f),
        alternatingTensorInclusion g 2 (twoFormCurvatureShiftedSolution g f)⟫ ≤ _
  change _ ≤ ⟪f, alternatingTensorInclusion g 2 (twoFormCurvatureShiftedSolution g f)⟫
  nlinarith

/-- The inverse-resolvent eigenvalue, after removing the actual coercive
shift, is nonnegative. The proof uses completed Hodge energy, so it does not
require a smooth representative of the eigenvector. -/
theorem twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : HasEigenvalue (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    0 ≤ μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) := by
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  have hn : 0 < ⟪f, f⟫ := real_inner_self_pos.mpr hf.2
  change 0 < ⟪(f : TensorL2 0 2 g), (f : TensorL2 0 2 g)⟫ at hn
  have he : twoFormCurvatureShiftedResolvent g f = μ • f := hf.apply_eq_smul
  have hnonneg := twoFormCurvatureShiftedResolvent_inner_nonneg g f
  rw [he] at hnonneg
  change 0 ≤ ⟪(f : TensorL2 0 2 g), μ • (f : TensorL2 0 2 g)⟫ at hnonneg
  rw [real_inner_smul_right] at hnonneg
  have hμnonneg : 0 ≤ μ := nonneg_of_mul_nonneg_left hnonneg hn
  have hμne : μ ≠ 0 := by
    intro hz
    have hfzero : twoFormCurvatureShiftedResolvent g f = 0 := by
      rw [he, hz, zero_smul]
    exact hf.2 ((twoFormCurvatureShiftedResolvent_injective g)
      (hfzero.trans (map_zero _).symm))
  have hμpos : 0 < μ := lt_of_le_of_ne hμnonneg hμne.symm
  have hb := twoFormCurvatureShiftedResolvent_hodge_bound g o f
  rw [he] at hb
  change (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) *
    ⟪μ • (f : TensorL2 0 2 g), μ • (f : TensorL2 0 2 g)⟫ ≤
      ⟪(f : TensorL2 0 2 g), μ • (f : TensorL2 0 2 g)⟫ at hb
  rw [real_inner_smul_left, real_inner_smul_right] at hb
  have hc : (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) * μ ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hμpos hn)).mp
    nlinarith [hb]
  apply sub_nonneg.mpr
  simpa only [one_div] using (le_div_iff₀ hμpos).mpr hc

/-- The actual completed Hodge energy is nonnegative on the full operator domain. -/
theorem hodgeLaplacianTwoFormL2_inner_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (hodgeLaplacianTwoFormL2 g).domain) :
    0 ≤ ⟪hodgeLaplacianTwoFormL2 g u, (u : (tensorL2AlternatingProjection g 2).range)⟫ := by
  obtain ⟨f, hf⟩ := (show (u : (tensorL2AlternatingProjection g 2).range) ∈
      (twoFormCurvatureShiftedResolvent g).range by
    rw [← hodgeLaplacianTwoFormL2_domain]; exact u.property)
  have hu : u = ⟨twoFormCurvatureShiftedResolvent g f,
      by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  rw [hu, hodgeLaplacianTwoFormL2_apply_resolvent]
  change 0 ≤ ⟪(f : TensorL2 0 2 g) -
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
      (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g),
    (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g)⟫
  rw [inner_sub_left, real_inner_smul_left]
  exact sub_nonneg.mpr (twoFormCurvatureShiftedResolvent_hodge_bound g o f)

end IndexTheory.Analysis
