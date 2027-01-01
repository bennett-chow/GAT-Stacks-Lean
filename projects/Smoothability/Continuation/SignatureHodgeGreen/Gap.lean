import Continuation.SignatureHodgeGreen.Inverse
import Continuation.SignatureHodgeSpectrum.Heat

/-! # A positive spectral gap for the actual two-form Hodge operator

The bounded Green operator supplies the gap uniformly over every nonzero
unshifted resolvent rate. No eigenvector smoothness is needed.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis

private theorem lower_bound_of_green_eigenvector
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : V →L[ℝ] V) {a : ℝ} (ha : 0 ≤ a) {v : V} (hv : v ≠ 0)
    (h : a • G v = v) : (‖G‖ + 1)⁻¹ ≤ a := by
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he := congrArg norm h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at he
  have hbound : 1 ≤ a * ‖G‖ := by
    apply (mul_le_mul_iff_left₀ hnorm).mp
    calc
      1 * ‖v‖ = a * ‖G v‖ := by rw [one_mul, he]
      _ ≤ a * (‖G‖ * ‖v‖) := mul_le_mul_of_nonneg_left (G.le_opNorm v) ha
      _ = (a * ‖G‖) * ‖v‖ := (mul_assoc _ _ _).symm
  have hc : 0 < ‖G‖ + 1 := by positivity
  rw [← one_div]
  apply (div_le_iff₀ hc).mpr
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

private theorem green_eigenvector_nonzero_rate
    (g : SmoothRiemannianMetric I M) {μ : ℝ} (hμ : μ ≠ 0)
    (f : (tensorL2AlternatingProjection g 2).range)
    (hf : twoFormCurvatureShiftedResolvent g f = μ • f)
    (ha : μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≠ 0) :
    (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) •
      twoFormCurvatureGreen g f = f := by
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  let K := eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap c⁻¹
  have hm : c⁻¹ ≠ μ := by
    intro he
    apply ha
    rw [← he, inv_inv, sub_self]
  have hp : K.starProjection f = 0 := by
    apply (K.starProjection_apply_eq_zero_iff).mpr
    intro w hw
    have hs := (twoFormCurvatureShiftedResolvent_isSelfAdjoint g).isSymmetric
    exact hs.orthogonalFamily_eigenspaces hm ⟨w, hw⟩ ⟨f, mem_eigenspace_iff.mpr hf⟩
  have hR : twoFormCurvatureShiftedResolvent g (μ⁻¹ • f) = f := by
    rw [map_smul, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hd : f ∈ (hodgeLaplacianTwoFormL2 g).domain := by
    rw [hodgeLaplacianTwoFormL2_domain]
    exact ⟨μ⁻¹ • f, hR⟩
  have hA : hodgeLaplacianTwoFormL2 g ⟨f, hd⟩ = (μ⁻¹ - c) • f := by
    have h := hodgeLaplacianTwoFormL2_apply_resolvent g (μ⁻¹ • f)
    have harg :
        (⟨twoFormCurvatureShiftedResolvent g (μ⁻¹ • f),
          by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨μ⁻¹ • f, rfl⟩⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) = ⟨f, hd⟩ := Subtype.ext hR
    rw [harg, hR] at h
    exact h.trans (sub_smul _ _ _).symm
  have h := twoFormCurvatureGreen_hodgeLaplacianTwoFormL2 g ⟨f, hd⟩
  rw [hA, map_smul] at h
  change (μ⁻¹ - c) • twoFormCurvatureGreen g f = f - K.starProjection f at h
  simpa only [hp, sub_zero] using h

/-- The nonzero Hodge rates have a uniform positive lower bound, produced from
compact geometry and the actual bounded Green operator. -/
theorem exists_hodgeLaplacianTwoFormL2_spectralGap
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ,
      HasEigenvalue (twoFormCurvatureShiftedResolvent g).toLinearMap μ →
        μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) = 0 ∨
          δ ≤ μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) := by
  refine ⟨(‖twoFormCurvatureGreen g‖ + 1)⁻¹, by positivity, ?_⟩
  intro μ hμ
  by_cases ha : μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) = 0
  · exact Or.inl ha
  right
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  exact lower_bound_of_green_eigenvector (twoFormCurvatureGreen g)
    (twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o hμ) hf.2
    (green_eigenvector_nonzero_rate g
      (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g hμ)) f
      hf.apply_eq_smul ha)

/-- Finite-dimensionality of the actual closed Hodge kernel, including the zero-space case. -/
theorem hodgeLaplacianTwoFormL2_ker_finiteDimensional (g : SmoothRiemannianMetric I M) :
    FiniteDimensional ℝ (hodgeLaplacianTwoFormL2 g).ker := by
  rw [hodgeLaplacianTwoFormL2_ker]
  exact twoFormCurvatureShiftedResolvent_eigenspace_finiteDimensional g _

end IndexTheory.Analysis
