/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
import Mathlib.Topology.Separation.Hausdorff

/-! # Frontier transport inside a relatively compact partial chart -/
set_option autoImplicit false
open Set
namespace RicciFlow.Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- The compact closure stays inside the chart, so its image acquires no extra
frontier at the edge of the chart. No closedness of the original set is needed. -/
theorem image_frontier_of_compact_closure
    (e : OpenPartialHomeomorph X Y) {S : Set X}
    (hK : IsCompact (closure S)) (hS : closure S ⊆ e.source) :
    e '' frontier S = frontier (e '' S) := by
  have hcl := image_closure_of_isCompact hK (e.continuousOn.mono hS)
  have ht : closure (e '' S) ⊆ e.target := by
    rw [← hcl]
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hS hx)
  have hh := (e.isImage_image_of_subset_source (subset_closure.trans hS)).frontier.image_eq
  rw [inter_eq_right.mpr (frontier_subset_closure.trans hS),
    inter_eq_right.mpr (frontier_subset_closure.trans ht)] at hh
  exact hh

end RicciFlow.Topology
