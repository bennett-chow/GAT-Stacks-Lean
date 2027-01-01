import Continuation.SignatureCoordinateNaturality.DensityComposition
import Continuation.SignatureJointDensity.Germ
import Continuation.SignatureNormalDensity.Jacobian

/-! The actual exponential density in a prescribed linear frame recovers the original Jacobian. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open NormalCoordinates Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

private theorem exponential_density (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : ‖v‖ < expMapC2Radius g p) :
    normalizedParamDensity g (expMap g p) v = normalJacobian g p v := by
  have hlocal (w : E) (hw : w ∈ (expMapDiffeo g p).source) :
      expMap g p =ᶠ[𝓝 w] (expMapDiffeo g p) := by
    filter_upwards [(expMapDiffeo g p).open_source.mem_nhds hw] with z hz
    exact (expMapDiffeo_apply_eq g p hz).symm
  exact normalizedParamDensity_congr_of_eventuallyEq g
    (hlocal v (mem_expMapDiffeo_source_of_norm_lt_radius g p hv))
    (hlocal 0 (zero_mem_expMapDiffeo_source g p))

/-- The determinant of an arbitrary fixed tangent frame cancels in the original density
ratio. On the original normal-coordinate ball it gives the unchanged normal Jacobian. -/
theorem normalizedParamDensity_expMap_comp_eq_normalJacobian
    (g : SmoothRiemannianMetric I M) (p : M) (L : E ≃L[ℝ] E) {v : E}
    (hv : ‖L v‖ < expMapC2Radius g p) :
    normalizedParamDensity g (expMap g p ∘ L) v = normalJacobian g p (L v) := by
  have hd (w : E) (hw : ‖w‖ < expMapC2Radius g p) :
      MDifferentiableAt 𝓘(ℝ, E) I (fun u : E => expMap g p u) w :=
    (expMap_contMDiffAt_infty_of_norm_lt_radius g p hw).mdifferentiableAt (by simp)
  have h₀ : ‖(0 : E)‖ < expMapC2Radius g p := by
    simpa only [norm_zero] using expMapC2Radius_pos g p
  exact (paramDensity_ratio_comp_continuousLinearEquiv g L (hd _ hv) (hd 0 h₀)).trans
    (exponential_density g p hv)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
