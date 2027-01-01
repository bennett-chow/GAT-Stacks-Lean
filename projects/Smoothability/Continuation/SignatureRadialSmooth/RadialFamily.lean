import Continuation.SignatureRadialMetric.All
import Continuation.DiracChartTransport.ChartFundamental

/-! Joint smoothness of the original radial curves on the original model ball. -/
noncomputable section
open Bundle Manifold Set Filter Metric Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open Exponential NormalCoordinates
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- The unchanged radial curves vary smoothly jointly in initial vector and time. -/
theorem radialCurve_joint_contMDiffOn (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn 𝓘(ℝ, E × ℝ) I ∞
      (fun q => expMap g p (show TangentSpace I p from q.2 • q.1))
      (ball (0 : E) (radialRadius g p) ×ˢ Ioo (-1 : ℝ) 2) := by
  rintro ⟨v, t⟩ ⟨hv, ht⟩
  have hv' : @norm E _ (show TangentSpace I p from v) < radialRadius g p := by
    simpa only [mem_ball, dist_zero_right] using hv
  have hnorm := norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv' ⟨ht.1.le, ht.2.le⟩
  have hsmul : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞
      (fun q : E × ℝ => q.2 • q.1) (v, t) :=
    (contDiff_snd.smul contDiff_fst).contMDiff.contMDiffAt
  exact ((expMap_contMDiffAt_infty_of_norm_lt_radius g p hnorm).comp (v, t)
    hsmul).contMDiffWithinAt

end DifferentialGeometry.Geometry.Riemannian.Variation
