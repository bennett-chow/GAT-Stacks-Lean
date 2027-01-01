/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Combinatorics.SetFamily.FinitePacking

/-!
# Finite covers from bounded disjoint packings

A uniform cardinal bound for every finite disjoint packing produces a
realized maximum. An intersection-recentering rule then turns that maximum
into a finite enlarged cover with centers in the original arbitrary set.
No topology, measurability or initially finite maximal packing is assumed.
This paper-I compatibility signature uses the existing, more general
SetFamily.FinitePacking theorem; its maximum-family proof is not duplicated.
-/

set_option autoImplicit false

namespace Set

/-- Bounded finite disjoint packings yield a finite enlarged cover. The
original set may be empty or arbitrary. Intersection recentering replaces
any assumption that the neighborhoods themselves arise from a metric. -/
theorem exists_finset_pairwiseDisjoint_cover_of_card_le
    {α : Type*} (X : Set α) (U V : α → Set α) (N : ℕ)
    (hself : ∀ x ∈ X, x ∈ U x)
    (hinter : ∀ x ∈ X, ∀ y ∈ X, (U x ∩ U y).Nonempty → U x ⊆ V y)
    (hcard : ∀ F : Finset α, (F : Set α) ⊆ X →
      Set.PairwiseDisjoint (F : Set α) U → F.card ≤ N) :
    ∃ F : Finset α, (F : Set α) ⊆ X ∧
      Set.PairwiseDisjoint (F : Set α) U ∧ F.card ≤ N ∧
      X ⊆ ⋃ y ∈ F, V y := by
  exact exists_finset_cover_of_pairwiseDisjoint_card_le X U V N
    (fun x hx => ⟨x, hself x hx⟩) hcard
    (fun x hx y hy hxy => hinter x hx y hy hxy (hself x hx))

end Set
