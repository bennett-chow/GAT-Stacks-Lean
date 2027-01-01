import Continuation.SignatureRadialAlternating.AlternatingSection

/-! Hodge commutation includes the actual zero branch of radial alternating transport. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- Actual Hodge star commutes with the original radial two-form section everywhere. -/
theorem metricHodgeStarTwoFormEndomorphism_radialAlternatingSection
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    IndexTheory.metricHodgeStarTwoFormEndomorphism g o y
        (radialTransportAlternatingSection g p a y) =
      radialTransportAlternatingSection g p
        (IndexTheory.metricHodgeStarTwoFormEndomorphism g o p a) y := by
  classical
  by_cases hy : y ∈ radialTransportSectionDomain g p
  · simpa only [radialTransportAlternatingSection, dite_eq_left hy] using
      IndexTheory.metricHodgeStarTwoFormEndomorphism_radialTransport g o p y hy a
  · simp only [radialTransportAlternatingSection, dite_eq_right hy, map_zero]

end DifferentialGeometry.Geometry.Riemannian.Variation
