/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz

/-! Upper pointwise slopes depend only on the local germ. -/
open Set Filter Metric
open scoped Topology ENNReal
namespace Metric
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Equal germs have equal pointwise upper slopes, including at isolated points. -/
theorem pointwiseLipschitz_congr_nhds {F G : X → Y} {x : X}
    (h : F =ᶠ[𝓝 x] G) : pointwiseLipschitz F x = pointwiseLipschitz G x := by
  apply limsup_congr
  have hx : F x = G x := h.self_of_nhds
  exact h.mono fun y hy => by rw [hy, hx]

end Metric
