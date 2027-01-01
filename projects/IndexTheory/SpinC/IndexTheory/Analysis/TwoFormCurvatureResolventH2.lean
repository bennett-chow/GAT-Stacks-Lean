import IndexTheory.Analysis.TensorResolventH2
import IndexTheory.Analysis.TwoFormCurvatureResolvent

/-! # Spectral H² realization of the weak two-form curvature solution

The full tensor weak equation supplies the adjusted right side for the rough
resolvent. Its spectral H² lift therefore represents the actual alternating L²
solution. Smoothness and chart Sobolev estimates require further regularity.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private def curvatureAdjustedRhs (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] TensorL2 0 2 g :=
  let U := (tensorL2AlternatingProjection g 2).range.subtypeL.comp
    (twoFormCurvatureShiftedResolvent g)
  (tensorL2AlternatingProjection g 2).range.subtypeL -
    (tensorL2TwoFormCurvaturePotential g).comp U -
    ‖alternatingL2TwoFormCurvaturePotential g‖ • U

variable [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M)

/-- The actual weak curvature solution, lifted to the tensor spectral H² space. -/
def twoFormCurvatureShiftedSolutionH2 :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] TensorHs g 0 2 2 :=
  (tensorResolventToH2 g 0 2).comp (curvatureAdjustedRhs g)

/-- The spectral H² solution represents exactly the actual alternating L² solution. -/
theorem twoFormCurvatureShiftedSolutionH2_toL2_apply
    (f : (tensorL2AlternatingProjection g 2).range) :
    tensorHsToL2
        (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g 0 2)
        (by norm_num : (0 : ℝ) ≤ 2) (twoFormCurvatureShiftedSolutionH2 g f) =
      (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g) := by
  rw [twoFormCurvatureShiftedSolutionH2, ContinuousLinearMap.comp_apply,
    tensorResolventToH2_toL2_apply]
  have h := congrArg (TensorH1ComplToTensorL2 g 0 2)
    (twoFormCurvatureShiftedSolution_eq_tensorResolvent g f)
  exact h.symm

/-- The spectral and alternating realizations commute with their L² inclusions. -/
theorem twoFormCurvatureShiftedSolutionH2_toL2 :
    (tensorHsToL2
        (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g 0 2)
        (by norm_num : (0 : ℝ) ≤ 2)).comp (twoFormCurvatureShiftedSolutionH2 g) =
      (tensorL2AlternatingProjection g 2).range.subtypeL.comp
        (twoFormCurvatureShiftedResolvent g) := by
  ext f
  exact twoFormCurvatureShiftedSolutionH2_toL2_apply g f

end IndexTheory.Analysis
