import Continuation.DeterminantCurvature.Curvature.Sections
import Continuation.DeterminantCurvature.Donor.DeterminantConnectionSmooth

/-! # The original supplied determinant curvature value -/

noncomputable section
open Bundle DifferentialGeometry Set
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.DeterminantCurvatureVariation4
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (A : SpinCConnectionForms4 C) (RA : SpinCFrameRegularity4 A g q)

/-- Intrinsic curvature of the supplied original line connection, independent
of the A_beta representation. Its smoothness instance is constructed from RA. -/
def suppliedCurvatureValue (x : M) (X Y : TangentSpace I x) : ℂ := by
  let : A.determinantCovariantDerivative.ContMDiffCovariantDerivative ∞ :=
    determinantCovariantDerivative_contMDiff A g q RA
  exact show ℂ from riemannOp A.determinantCovariantDerivative x X Y
    (show C.determinantCore.Fiber x from (1 : ℂ))

end IndexTheory.SpinCIndex.ProSuppliedConnectionConsumer
