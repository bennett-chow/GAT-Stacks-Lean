/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Combinatorics.SetFamily.FiniteUnionCover
import RicciFlow.Combinatorics.SetFamily.BoundedCardinality

/-! # Combining covers over all patterns with bounded support -/

set_option autoImplicit false

namespace Set

/-- A set whose points have at most q marked positions in a nonempty
finite index set is covered by at most (q+1)*card(s)^q times a common
per-pattern bound. The family contains every support size up to q;
it is not restricted to patterns with exactly q marked positions. -/
theorem exists_finset_cover_of_bounded_patterns
    {ι α : Type*} (s : Finset ι) (hs : s.Nonempty) (q : ℕ)
    (Q : Set α) (pattern : α → Finset ι) (U : α → Set α)
    (B : ℝ) (hB : 0 ≤ B)
    (hpattern : ∀ x ∈ Q, pattern x ⊆ s ∧ (pattern x).card ≤ q)
    (hcover : ∀ p : Finset ι, p ⊆ s → p.card ≤ q →
      ∃ v : Finset α, (v : Set α) ⊆ {x ∈ Q | pattern x = p} ∧
        (v.card : ℝ) ≤ B ∧ {x ∈ Q | pattern x = p} ⊆ ⋃ x ∈ v, U x) :
    ∃ v : Finset α, (v : Set α) ⊆ Q ∧
      (v.card : ℝ) ≤ ((q + 1) * s.card ^ q : ℕ) * B ∧ Q ⊆ ⋃ x ∈ v, U x := by
  classical
  let F := s.powerset.filter (fun p => p.card ≤ q)
  let C := fun p : Finset ι => {x ∈ Q | pattern x = p}
  have hQC : (⋃ p ∈ F, C p) = Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, _, hp⟩ := mem_iUnion₂.mp hx
      exact hp.1
    · intro hx
      exact mem_iUnion₂.mpr ⟨pattern x,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hpattern x hx).1,
          (hpattern x hx).2⟩, hx, rfl⟩
  obtain ⟨v, hvQ, hvB, hvcover⟩ := exists_finset_cover_finite_union F C U B (by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    exact hcover p (Finset.mem_powerset.mp hh.1) hh.2)
  rw [hQC] at hvQ hvcover
  refine ⟨v, hvQ, ?_, hvcover⟩
  have hc : (F.card : ℝ) ≤ ((q + 1) * s.card ^ q : ℕ) := by
    exact_mod_cast Finset.card_filter_powerset_card_le s q hs
  exact hvB.trans (mul_le_mul_of_nonneg_right hc hB)

end Set
