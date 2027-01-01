/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Smaller fiber tubes stay away from the exterior of a normal chart

A partial homeomorphism with source `A × ball 0 r` sends compact smaller
fiber tubes to compact sets. If its inverse retains a continuous base map,
every exterior point over `A` has a neighborhood avoiding that smaller tube.
No continuity of a distance function outside the chart is required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Set Filter
open scoped Topology

namespace OpenPartialHomeomorph

variable {P X E : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
  [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [ProperSpace E]

/-- Near an exterior point, points in a retained-base ball chart have inverse
fiber norm larger than any strictly smaller radius. -/
theorem eventually_lt_norm_symm_of_notMem_target
    (e : OpenPartialHomeomorph (P × E) X) (π : X → P) (hπ : Continuous π)
    {A : Set P} (hA : IsOpen A) {r c : ℝ}
    (hsource : e.source = A ×ˢ Metric.ball 0 r)
    (hbase : ∀ z ∈ e.target, (e.symm z).1 = π z)
    (hcr : c < r) {x : X} (hx : x ∉ e.target) (hxA : π x ∈ A) :
    ∀ᶠ z in 𝓝 x, z ∈ e.target → c < ‖(e.symm z).2‖ := by
  obtain ⟨K, hK, hxK, hKA⟩ := exists_compact_subset hA hxA
  let C : Set (P × E) := K ×ˢ Metric.closedBall 0 c
  have hC : IsCompact C := hK.prod (isCompact_closedBall 0 c)
  have hCs : C ⊆ e.source := by
    rw [hsource]
    exact prod_mono hKA (Metric.closedBall_subset_ball hcr)
  have himage : IsCompact (e '' C) := hC.image_of_continuousOn (e.continuousOn.mono hCs)
  have himageT : e '' C ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (hCs hz)
  have hximage : x ∉ e '' C := fun h => hx (himageT h)
  have hb : ∀ᶠ z in 𝓝 x, π z ∈ K :=
    hπ.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hxK)
  filter_upwards [himage.isClosed.isOpen_compl.mem_nhds hximage, hb] with z hz hzK
  intro hzT
  by_contra hn
  have hv : (e.symm z).2 ∈ Metric.closedBall 0 c := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt hn
  have hzc : e.symm z ∈ C := ⟨by rwa [hbase z hzT], hv⟩
  exact hz ⟨e.symm z, hzc, e.right_inv hzT⟩

end OpenPartialHomeomorph
