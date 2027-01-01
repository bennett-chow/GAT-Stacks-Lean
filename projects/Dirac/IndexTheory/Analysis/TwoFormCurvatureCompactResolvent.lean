import IndexTheory.Analysis.AlternatingSobolevCompactInclusion
import IndexTheory.Analysis.TwoFormCurvatureResolvent
import IndexTheory.Analysis.AlternatingSobolevDimension

/-! # Compactness of the shifted two-form curvature resolvent -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

variable (g : SmoothRiemannianMetric I M)

/-- The actual shifted curvature resolvent is compact, including dimension zero. -/
theorem twoFormCurvatureShiftedResolvent_isCompactOperator :
    IsCompactOperator (twoFormCurvatureShiftedResolvent g) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hP := tensorL2AlternatingProjection_eq_zero_of_finrank_lt g 2 (by omega)
    have hrange : (tensorL2AlternatingProjection g 2).range = ⊥ := by
      rw [hP]
      exact LinearMap.range_zero
    let : Subsingleton (tensorL2AlternatingProjection g 2).range :=
      Submodule.subsingleton_iff_eq_bot.mpr hrange
    have hR : twoFormCurvatureShiftedResolvent g = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      exact Subsingleton.elim _ _
    rw [hR]
    exact isCompactOperator_zero
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    exact shiftedPotentialResolvent_isCompactOperator (alternatingTensorInclusion g 2)
      (alternatingTensorInclusion_isCompactOperator g 2)
      (alternatingL2TwoFormCurvaturePotential g) le_rfl

end IndexTheory.Analysis
