/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Connectedness from actual connected generators -/

open Set
namespace Subgroup
variable {X G : Type*} [TopologicalSpace X] [ConnectedSpace X]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- A continuous connected parameter family through the identity generates
a connected group when its algebraic subgroup closure is the whole group. -/
theorem connectedSpace_of_closure_range_eq_top
    (f : X → G) (hf : Continuous f) (x₀ : X) (hzero : f x₀ = 1)
    (hgen : Subgroup.closure (range f) = ⊤) : ConnectedSpace G := by
  let S := connectedComponentOfOne G
  have hrange : range f ⊆ (S : Set G) :=
    (isConnected_range hf).isPreconnected.subset_connectedComponent ⟨x₀, hzero⟩
  have hS : S = ⊤ := top_le_iff.mp (hgen ▸ (Subgroup.closure_le S).mpr hrange)
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨1, ?_⟩
  change (S : Set G) = univ
  rw [hS]
  rfl

end Subgroup
