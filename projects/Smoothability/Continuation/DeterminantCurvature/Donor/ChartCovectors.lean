import Continuation.SpinCCompatibility.Donor.DiracInverseChart
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! Selected original curvature producer. Exact source ranges/hashes:
work/determinant-curvature-port/ReferenceCurvature/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
open Bundle DifferentialGeometry Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- A local frame domain expressed in one manifold chart. -/
def metricChartFrameDomain (a : M) (U : Set M) : Set E :=
  (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
theorem isOpen_metricChartFrameDomain (a : M) {U : Set M} (hU : IsOpen U) :
    IsOpen (metricChartFrameDomain (I := I) a U) :=
  (continuousOn_extChartAt_symm (I := I) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) a) hU

end IndexTheory.Index

namespace IndexTheory.Index.Spin4.BundleSquareTransport4
section Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback of an actual tangent one-form along the inverse manifold chart. -/
def inverseChartPullback (B : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (a : M) (z : E) : E →L[ℝ] F :=
  (B ((extChartAt I a).symm z)).comp
    ((mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z).comp
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm.toContinuousLinearMap)

end Transport
end IndexTheory.Index.Spin4.BundleSquareTransport4
end
