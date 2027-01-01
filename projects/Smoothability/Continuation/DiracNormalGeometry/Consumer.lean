import Continuation.DiracNormalGeometry.All

/-! Uniform injectivity on actual metric tangent disks, consumed from the framed construction. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

-- The original exponential is injective on one common closed metric disk in every tangent fiber.
example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∀ x : M, Set.InjOn (TauCeti.Manifold.riemannianExp I M x)
      {v : TangentSpace I x | ‖v‖ ≤ 4 * ρ} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  obtain ⟨ρ, hρ, U, -, hslices⟩ := exists_framed_exponential_slices c
  refine ⟨ρ, hρ, ?_⟩
  intro x
  obtain ⟨ψ, -, -, hf, -, -, -, -, hmargin, -⟩ := hslices x x (c.mem_cover x)
  let q := metricCoframe c x x
  intro u hu v hv heq
  have hu' : q u ∈ Metric.closedBall 0 (4 * ρ) := by
    rw [Metric.mem_closedBall, dist_zero_right, q.norm_map]
    exact hu
  have hv' : q v ∈ Metric.closedBall 0 (4 * ρ) := by
    rw [Metric.mem_closedBall, dist_zero_right, q.norm_map]
    exact hv
  apply q.injective
  apply ψ.injOn (hmargin hu') (hmargin hv')
  rw [hf, hf]
  change TauCeti.Manifold.riemannianExp I M x
      ((q.toContinuousLinearEquiv s.metric).symm ((q.toContinuousLinearEquiv s.metric) u)) =
    TauCeti.Manifold.riemannianExp I M x
      ((q.toContinuousLinearEquiv s.metric).symm ((q.toContinuousLinearEquiv s.metric) v))
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using heq

end Smoothability.SpinSpinCCompatibility
