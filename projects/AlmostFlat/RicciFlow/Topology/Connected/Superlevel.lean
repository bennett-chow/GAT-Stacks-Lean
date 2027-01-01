/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Compactness.SublevelComponents

/-! Connected closed superlevels from compactness and uniqueness of local maxima. -/
open Set Filter Topology

variable {X α : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
  [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]

/-- A compact closed superlevel is preconnected when it contains at most one
local maximum of the original function. -/
theorem Continuous.isPreconnected_ge_of_subsingleton_localMax
    {f : X → α} (hf : Continuous f) {a : α} (ha : IsCompact {x | a ≤ f x})
    (hmax : {p | a ≤ f p ∧ IsLocalMax f p}.Subsingleton) :
    IsPreconnected {x | a ≤ f x} := by
  by_cases hne : ({x | a < f x} : Set X).Nonempty
  · have hc : IsPreconnected {x | a < f x} :=
      hf.isPreconnected_gt_of_subsingleton_localMax ha
        (fun p hp q hq => hmax ⟨hp.1.le, hp.2⟩ ⟨hq.1.le, hq.2⟩)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp, _, hpmax⟩ := hf.exists_isLocalMax_mem_connectedComponentIn_gt ha hx
    have hpa : a < f p := connectedComponentIn_subset {y | a < f y} x hp
    have he : closure {x | a < f x} = {x | a ≤ f x} := by
      apply Subset.antisymm
      · exact closure_minimal (fun y hy => hy.le) (isClosed_le continuous_const hf)
      · intro y hy
        by_contra hn
        have hymax : IsLocalMax f y := by
          have hv : {x | a < f x}ᶜ ∈ 𝓝 y := mem_of_superset
            (isOpen_compl_iff.mpr isClosed_closure |>.mem_nhds hn)
            (compl_subset_compl.mpr subset_closure)
          filter_upwards [hv] with z hz
          exact (le_of_not_gt hz).trans hy
        have hyp : y = p := hmax ⟨hy, hymax⟩ ⟨hpa.le, hpmax⟩
        exact hn (hyp ▸ subset_closure hpa)
    rw [← he]
    exact hc.closure
  · apply Set.Subsingleton.isPreconnected
    intro p hp q hq
    have hbound (z : X) : f z ≤ a := le_of_not_gt (fun hz => hne ⟨z, hz⟩)
    exact hmax ⟨hp, Filter.Eventually.of_forall (fun z => (hbound z).trans hp)⟩
      ⟨hq, Filter.Eventually.of_forall (fun z => (hbound z).trans hq)⟩
