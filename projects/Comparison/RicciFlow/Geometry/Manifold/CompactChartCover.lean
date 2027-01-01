/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Finite compact coordinate covers

A compact charted space with locally compact model is covered by finitely many
compact pieces contained in canonical chart domains. The coordinate images are
compact and lie entirely inside the corresponding chart targets.
-/

open Set Topology

namespace ChartedSpace

variable {H M : Type*} [TopologicalSpace H] [LocallyCompactSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]

/-- A compact charted space admits finitely many compact coordinate pieces covering it. -/
theorem exists_finite_compact_chart_cover :
    ∃ S : Finset M, ∃ K : M → Set H,
      (∀ p, IsCompact (K p) ∧ K p ⊆ (chartAt H p).target) ∧
      ∀ x : M, ∃ p ∈ S, x ∈ (chartAt H p).source ∧ chartAt H p x ∈ K p := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose L hL hxL hsource using
    (fun p : M => exists_compact_subset (chartAt H p).open_source (mem_chart_source H p))
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M => interior (L p)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, hxL x⟩)
  refine ⟨S, fun p => chartAt H p '' L p, ?_, ?_⟩
  · intro p
    exact ⟨(hL p).image_of_continuousOn ((chartAt H p).continuousOn.mono (hsource p)),
      fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact (chartAt H p).map_source (hsource p hx)⟩
  · intro x
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact ⟨p, hp, hsource p (interior_subset hx), x, interior_subset hx, rfl⟩

end ChartedSpace
