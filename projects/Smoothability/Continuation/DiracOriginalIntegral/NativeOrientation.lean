import Continuation.DiracOriginalIntegral.OrientationComparison
import Continuation.DeterminantOrientation.SpinOrientation
import Continuation.DiracCurvatureIntegral.NativeIntegral

/-! The original tangent Spin orientations commute with the carrier equivalence. -/
noncomputable section
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- The original smooth-chart orientation becomes the original integration orientation. -/
@[simp]
theorem equivOrientation_manifoldOrientation :
    DifferentialGeometry.ManifoldOrientation.equivOrientation s.manifoldOrientation =
      s.topFormOrientation := by
  ext x
  simp only [DifferentialGeometry.ManifoldOrientation.equivOrientation_apply_orientationAt,
    s.manifoldOrientation_orientation, s.topFormOrientation_orientationAt]

/-- The inverse orientation comparison recovers the original smooth-chart orientation. -/
@[simp]
theorem equivOrientation_symm_topFormOrientation :
    DifferentialGeometry.ManifoldOrientation.equivOrientation.symm s.topFormOrientation =
      s.manifoldOrientation := by
  rw [← s.equivOrientation_manifoldOrientation, Equiv.symm_apply_apply]

end Smoothability.TangentSpinLift
