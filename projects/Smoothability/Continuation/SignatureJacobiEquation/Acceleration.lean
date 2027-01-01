import Continuation.SignatureJacobiEquation.Variation
import Continuation.SignatureJacobiField.All

/-! Zero covariant acceleration of the original radial exponential on its full domain. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential Geodesic CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- Every original radial exponential is a geodesic at every time in its actual domain. -/
theorem covDerivAlong_radialCurve_velocity_eq_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {t : ℝ}
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p) :
    covDerivAlong g (VolumeComparison.radialCurve g p x)
      (curveVelocity (VolumeComparison.radialCurve g p x)) t = 0 := by
  let : T2Space M := gauss_t2Space_base I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let v : TangentSpace I p := x
  let γ := VolumeComparison.radialCurve g p x
  have hd : t ∈ TauCeti.Manifold.geodesicInterval I M p v := by
    rw [TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain,
      ← expDomain_eq_native g p]
    exact ht
  have heq : γ = TauCeti.Manifold.maximalGeodesic I M p v := by
    funext s
    exact (expMap_smul_eq_maximalGeodesic g p v s).trans
      (congrFun (maximalGeodesic_eq_native g p v) s)
  have hacc := ((TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen
    (I := I) TauCeti.Manifold.isOpen_geodesicInterval).mp
      (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn).2 t hd
  have hx : extChartAt I (γ t) (γ t) ∈ interior ((extChartAt I (γ t)).target : Set E) := by
    rw [(isOpen_extChartAt_target (γ t)).interior_eq]
    exact mem_extChartAt_target (γ t)
  rw [covDerivAlong_eq_alongCurve g γ (curveVelocity γ) t hx]
  have hvel : curveVelocity (I := I) γ = TauCeti.Manifold.curveVelocity I γ := by
    funext s
    exact (TauCeti.Manifold.curveVelocity_apply (I := I) (γ := γ) (t := s)).symm
  rw [hvel, ← CovariantDerivative.acceleration_def, heq]
  exact hacc

end DifferentialGeometry.Geometry.Riemannian.Variation
