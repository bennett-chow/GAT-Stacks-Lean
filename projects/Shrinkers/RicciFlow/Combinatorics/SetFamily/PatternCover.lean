/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Combinatorics.SetFamily.IteratedCover

/-! # Finite cover iteration with a bounded number of exceptional steps -/

set_option autoImplicit false
open scoped BigOperators

namespace Finset

/-- If at most q indices incur the exceptional coefficient H, the
product of the step bounds is at most H^q*G^card(s), for G,H>=1. -/
theorem prod_ite_le_pow_card_bound
    {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    {G H : ℝ} (hG : 1 ≤ G) (hH : 1 ≤ H) (q : ℕ)
    (hq : (s.filter P).card ≤ q) :
    (∏ j ∈ s, if P j then H else G) ≤ H ^ q * G ^ s.card := by
  rw [prod_ite]
  simp only [prod_const]
  exact mul_le_mul (pow_le_pow_right₀ hH hq)
    (pow_le_pow_right₀ hG (card_filter_le _ _))
    (pow_nonneg (zero_le_one.trans hG) _) (pow_nonneg (zero_le_one.trans hH) _)

end Finset

namespace Set

/-- For one fixed pattern of good and exceptional scales, iterating
the local covers gives at most card(u0)*H^q*G^m centers. This includes
q=0, q>m, and m=0, and never uses a negative natural-number exponent. -/
theorem exists_finset_cover_iterated_of_bad_scale_count
    {α : Type*} (Q : Set α) (U : ℕ → α → Set α)
    (P : ℕ → Prop) [DecidablePred P] {G H : ℝ} (hG : 1 ≤ G) (hH : 1 ≤ H)
    (u₀ : Finset α) (hu₀Q : (u₀ : Set α) ⊆ Q) (hcover₀ : Q ⊆ ⋃ x ∈ u₀, U 0 x)
    (m q : ℕ) (hq : ((Finset.range m).filter P).card ≤ q)
    (hstep : ∀ j < m, ∀ x ∈ Q, ∃ v : Finset α, (v : Set α) ⊆ Q ∧
      (v.card : ℝ) ≤ (if P j then H else G) ∧ Q ∩ U j x ⊆ ⋃ y ∈ v, U (j + 1) y) :
    ∃ v : Finset α, (v : Set α) ⊆ Q ∧
      (v.card : ℝ) ≤ (u₀.card : ℝ) * H ^ q * G ^ m ∧ Q ⊆ ⋃ y ∈ v, U m y := by
  have hB (j : ℕ) (_hj : j < m) : 0 ≤ if P j then H else G := by
    split_ifs <;> exact zero_le_one.trans ‹_›
  obtain ⟨v, hvQ, hcard, hcover⟩ := exists_finset_cover_iterated Q U
    (fun j => if P j then H else G) u₀ hu₀Q hcover₀ m hB hstep
  refine ⟨v, hvQ, ?_, hcover⟩
  have hp := Finset.prod_ite_le_pow_card_bound (Finset.range m) P hG hH q hq
  rw [Finset.card_range] at hp
  exact hcard.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg u₀.card))

end Set
