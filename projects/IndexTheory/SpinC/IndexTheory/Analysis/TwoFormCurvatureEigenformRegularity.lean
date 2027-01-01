import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Analysis.TwoFormCurvatureResolventRegularity
import IndexTheory.Analysis.SmoothCoreHodgeLaplacian

/-! # Actual differential eigenforms of the completed curvature resolvent -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- Every completed resolvent eigenvector has an actual smooth differential
Hodge eigenform representative, with both its L² value and eigenvalue fixed. -/
theorem exists_smooth_hodge_eigenform_of_resolvent_eigenvector
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (f : (tensorL2AlternatingProjection g 2).range) (μ : ℝ)
    (hf : twoFormCurvatureShiftedResolvent g f = μ • f) :
    ∃ α : DifferentialForm I M 2,
      smoothFormToAlternatingL2 g 2 α = f ∧
      metricHodgeLaplacianTwoForm g o α =
        (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) • α := by
  by_cases hμ : μ = 0
  · have hf0 : f = 0 := (twoFormCurvatureShiftedResolvent_injective g)
      (by simpa only [hμ, zero_smul, map_zero] using hf)
    exact ⟨0, by rw [map_zero, hf0], by rw [map_zero, smul_zero]⟩
  obtain ⟨α, hα⟩ := exists_smooth_twoFormCurvatureShiftedResolvent_eigenvector g f μ hf
  refine ⟨α, hα, ?_⟩
  have hR : smoothFormToAlternatingL2 g 2
      (metricHodgeLaplacianTwoForm g o α +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α) = μ⁻¹ • f := by
    apply twoFormCurvatureShiftedResolvent_injective g
    rw [twoFormCurvatureShiftedResolvent_smoothForm g o α, hα,
      map_smul, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hA : metricHodgeLaplacianTwoForm g o α +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α = μ⁻¹ • α := by
    apply smoothFormToAlternatingL2_injective g 2
    rw [map_smul, hα]
    exact hR
  rw [sub_smul]
  exact eq_sub_of_add_eq hA

end IndexTheory.Analysis
