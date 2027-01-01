import Continuation.SignatureNormalChart.Radius

/-! An actual local inverse of a framed exponential recovers the original normal-chart germ. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

/-- Every genuine local inverse of the original framed exponential has the original
normal-chart inverse germ after undoing the frame. Only local forward agreement is required. -/
theorem normalChartAt_eventuallyEq_linear_inverse (g : SmoothRiemannianMetric I M)
    (p : M) (L : E ≃L[ℝ] E) (ψ : OpenPartialHomeomorph E M) (h₀ : (0 : E) ∈ ψ.source)
    (hψ : (ψ : E → M) =ᶠ[𝓝 (0 : E)] expMap g p ∘ L) :
    L ∘ ψ.symm =ᶠ[𝓝 p] normalChartAt g p := by
  have hzero : ψ 0 = p := by
    have h := hψ.eq_of_nhds
    change ψ 0 = expMap g p (L 0) at h
    rw [map_zero] at h
    exact h.trans (expMap_zero g p)
  have hp : p ∈ ψ.target := hzero ▸ ψ.map_source h₀
  have hinvzero : ψ.symm p = 0 := by rw [← hzero, ψ.left_inv h₀]
  have hi : Tendsto ψ.symm (𝓝 p) (𝓝 (0 : E)) := by
    simpa only [hinvzero] using (ψ.continuousAt_symm hp).tendsto
  have hL : Tendsto (L ∘ ψ.symm) (𝓝 p) (𝓝 (0 : E)) := by
    simpa only [map_zero] using L.continuous.continuousAt.tendsto.comp hi
  have hball := hL.eventually (Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos g p))
  filter_upwards [hψ.comp_tendsto hi, hball, ψ.open_target.mem_nhds hp] with q hq hb hqt
  have hn : ‖L (ψ.symm q)‖ < expMapC2Radius g p := by
    simpa only [Function.comp_apply, Metric.mem_ball, dist_zero_right] using hb
  have ht := ball_subset_normalChartAt_target g p hn
  have he : q = expMap g p (L (ψ.symm q)) := by
    change ψ (ψ.symm q) = expMap g p (L (ψ.symm q)) at hq
    rwa [ψ.right_inv hqt] at hq
  change L (ψ.symm q) = normalChartAt g p q
  calc
    _ = normalChartAt g p (expMap g p (L (ψ.symm q))) := by
      rw [← normalChartAt_symm_apply g p ht]
      exact (normalChartAt_right_inv g p ht).symm
    _ = _ := congrArg (normalChartAt g p) he.symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
