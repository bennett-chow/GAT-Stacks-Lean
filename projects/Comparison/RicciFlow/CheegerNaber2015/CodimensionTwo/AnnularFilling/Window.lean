import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Clopen

/-! A closed embedded cylinder captures all nearby points of its inner window. -/
noncomputable section
open Set Metric
namespace Metric
variable {V Z M : Type*} [MetricSpace V] [ProperSpace V] [TopologicalSpace Z] [CompactSpace Z]
  [TopologicalSpace M] [T2Space M]

/-- A connected neighborhood which meets the chart interior and avoids its parameter edge
is contained in the actual chart. This provides coverage in the original manifold. -/
theorem subset_open_cylinder_of_connected_window {ψ : V × Z → M} {P : M → V} {c : V}
    {r e : ℝ} (hψ : ContinuousOn ψ (closedBall c r ×ˢ univ))
    (ho : IsOpen (ψ '' (ball c r ×ˢ (univ : Set Z))))
    (hp : ∀ a ∈ closedBall c r ×ˢ (univ : Set Z), dist (P (ψ a)) a.1 ≤ e)
    {S : Set M} (hS : IsPreconnected S) (hne : (S ∩ ψ '' (ball c r ×ˢ (univ : Set Z))).Nonempty)
    (hs : ∀ x ∈ S, dist (P x) c + e < r) : S ⊆ ψ '' (ball c r ×ˢ (univ : Set Z)) := by
  have hc := ((isCompact_closedBall c r).prod (isCompact_univ (X := Z))).image_of_continuousOn hψ
  have hi : ball c r ×ˢ (univ : Set Z) ⊆ closedBall c r ×ˢ univ :=
    prod_mono_left ball_subset_closedBall
  apply hS.subset_of_closure_inter_subset ho hne
  rintro x ⟨hx,hxS⟩
  obtain ⟨a, ha, rfl⟩ := closure_minimal (image_mono hi) hc.isClosed hx
  have h := hp a ha
  rw [dist_comm] at h
  exact ⟨a, ⟨mem_ball.mpr (by linarith [dist_triangle a.1 (P (ψ a)) c, hs (ψ a) hxS]), ha.2⟩, rfl⟩

end Metric
