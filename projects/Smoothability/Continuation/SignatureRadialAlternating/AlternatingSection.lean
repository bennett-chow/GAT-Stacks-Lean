import Continuation.SignatureRadialSmooth.All
import Continuation.SignatureInducedConnection.Alternating

/-! The original radial alternating section, original inverse and original zero extension. -/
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
/-- The alternating form obtained by the canonical radial transport inverse,
with the same zero extension as the tangent radial section. -/
def radialTransportAlternatingSection (g : SmoothRiemannianMetric I M) (p : M)
    {k : ℕ} (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ := by
  classical
  exact fun y => if h : y ∈ radialTransportSectionDomain g p then
    a.compContinuousLinearMap (radialTransportInverseAt g p y h) else 0

/-- The canonical radial form evaluated on radially transported slots. -/
theorem radialTransportAlternatingSection_apply_radial
    (g : SmoothRiemannianMetric I M) (p y : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
    (hy : y ∈ radialTransportSectionDomain g p) (v : Fin k → TangentSpace I p) :
    radialTransportAlternatingSection g p a y (fun i => radialTransportSection g p (v i) y) =
      a v := by
  simp only [radialTransportAlternatingSection, dite_eq_left hy,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact radialTransportInverseAt_left_inverse g p y hy (v i)

@[simp] theorem radialTransportAlternatingSection_center
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialTransportAlternatingSection g p a p = a := by
  ext v
  simpa only [radialTransportSection_center] using radialTransportAlternatingSection_apply_radial
    g p p a (mem_radialTransportSectionDomain_self g p) v


end DifferentialGeometry.Geometry.Riemannian.Variation
