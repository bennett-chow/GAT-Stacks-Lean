/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Thickening

/-! # The actual local deleted set after an inverse-chart pullback and clipping -/

noncomputable section
open Set Metric
namespace RicciFlow.VolumeDichotomy.Closing
variable {V M : Type*} [PseudoMetricSpace V] [TopologicalSpace M]

/-- The inverse chart is required continuous only on its genuine open target.
Clipping the complement of the actual regular locus gives a globally closed
spatial set, with no assertion about the inverse chart outside its target. -/
theorem clipped_inverse_chart_deleted_set_closed
    {O : Set V} (op : IsOpen O) {ψ : V → M} (continuous : ContinuousOn ψ O)
    {R : Set M} (regular : IsOpen R) (c : V) (Ri : ℝ) :
    IsClosed (closedBall c Ri \ (O ∩ ψ ⁻¹' R)) := by
  exact isClosed_closedBall.sdiff (continuous.isOpen_inter_preimage op regular)

omit [TopologicalSpace M] in
/-- On the smaller genuine chart ball, the clipped set deletes precisely the
points whose actual inverse-chart image is outside the supplied regular locus. -/
theorem regular_ball_sdiff_inverse_chart_deleted_set
    {O : Set V} {ψ : V → M} {R : Set M} {c : V} {r Ri : ℝ}
    (inside : ball c r ⊆ O) (nested : r ≤ Ri) :
    ball c r \ (closedBall c Ri \ (O ∩ ψ ⁻¹' R)) = ball c r ∩ ψ ⁻¹' R := by
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    refine ⟨hy, ?_⟩
    by_contra hr
    exact hn ⟨mem_closedBall.mpr ((mem_ball.mp hy).le.trans nested),
      fun h => hr h.2⟩
  · rintro ⟨hy, hr⟩
    exact ⟨hy, fun h => h.2 ⟨inside hy, hr⟩⟩

end RicciFlow.VolumeDichotomy.Closing
