/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.Bases

/-!
# Second countable subspaces from countable families of open sets

Two general facts, used for the regular part of a metric flow
(`RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable`):

- `TopologicalSpace.secondCountableTopology_subtype_of_forall_isOpen`: if a countable family of
  open sets of `X` contains, for every point `x` of `A` and every open `V ∋ x`, a member `W` with
  `x ∈ W ⊆ V`, then the subspace `A` is second countable. Points of `X` outside `A` play no role,
  and `X` itself need not be second countable.
- `TopologicalSpace.countable_setOf_isOpen_singleton`: a separable space has only countably many
  isolated points.
-/

open Set

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- **A countable family of open sets that is a neighbourhood basis at every point of `A` makes
the subspace `A` second countable.** The preimages of the members under the inclusion form a
countable basis of `A`. -/
theorem secondCountableTopology_subtype_of_forall_isOpen {A : Set X} {𝒲 : Set (Set X)}
    (hc : 𝒲.Countable) (ho : ∀ W ∈ 𝒲, IsOpen W)
    (hb : ∀ x ∈ A, ∀ V : Set X, IsOpen V → x ∈ V → ∃ W ∈ 𝒲, x ∈ W ∧ W ⊆ V) :
    SecondCountableTopology A := by
  refine IsTopologicalBasis.secondCountableTopology (b := (Subtype.val ⁻¹' ·) '' 𝒲) ?_
    (hc.image _)
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact (ho W hW).preimage continuous_subtype_val
  · intro a u hau hu
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨W, hW, haW, hWV⟩ := hb a a.2 V hV hau
    exact ⟨_, ⟨W, hW, rfl⟩, haW, preimage_mono hWV⟩

/-- **A separable space has only countably many isolated points**: every isolated point lies in
every dense set. -/
theorem countable_setOf_isOpen_singleton [SeparableSpace X] :
    {x : X | IsOpen ({x} : Set X)}.Countable := by
  obtain ⟨C, hCc, hCd⟩ := exists_countable_dense X
  refine hCc.mono fun x hx => ?_
  obtain ⟨c, hcC, hc⟩ := hCd.exists_mem_open hx (singleton_nonempty x)
  rwa [mem_singleton_iff.mp hc] at hcC

end TopologicalSpace
