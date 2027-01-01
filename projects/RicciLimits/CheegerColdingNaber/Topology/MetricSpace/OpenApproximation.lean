/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Thickening

/-! Small additive distortion gives genuine open source approximations
even when the approximation map is discontinuous. Erode the target set
by a larger distance buffer before taking its source preimage. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace Metric
/-- The preimage of a target set eroded by more than the additive
upper-distortion error lies in the interior of the original preimage. -/
theorem preimage_eroded_subset_interior
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) {δ r : ℝ} (hδr : δ < r)
    (hdis : ∀ x y, dist (f x) (f y) ≤ dist x y + δ) (U : Set Y) :
    f ⁻¹' (cthickening r Uᶜ)ᶜ ⊆ interior (f ⁻¹' U) := by
  intro x hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r - δ, sub_pos.mpr hδr, ?_⟩
  intro y hy
  by_contra hyU
  have hxy : dist (f x) (f y) ≤ r := by
    have hh := hdis x y
    have hd : dist y x < r - δ := hy
    rw [dist_comm y x] at hd
    linarith
  exact hx (mem_cthickening_of_dist_le (f x) (f y) r _ hyU hxy)
end Metric
