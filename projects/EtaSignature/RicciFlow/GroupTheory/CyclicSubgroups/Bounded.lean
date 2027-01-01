/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.CyclicSubgroups.Finite

/-! # Smaller power bounds for exact cyclic enumeration

The original executable carrier can be evaluated with any bound at least the
order of the element. The order appears only in proofs, never in the arithmetic.
-/

namespace FiniteCyclicSubgroups

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A proved upper bound on the order shortens the power enumeration. -/
theorem powersCarrier_eq_range_image (g : G) (b : ℕ) (hb : orderOf g ≤ b) :
    powersCarrier g = (Finset.range b).image (fun n => g ^ n) := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨n % orderOf g,
      Finset.mem_range.mpr ((Nat.mod_lt _ (orderOf_pos g)).trans_le hb), pow_mod_orderOf g n⟩
  · rintro hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨n % Fintype.card G,
      Finset.mem_range.mpr (Nat.mod_lt _ Fintype.card_pos), pow_mod_card g n⟩

/-- A uniform order bound gives the same canonical set of distinct cyclic carriers. -/
theorem cyclicCarriers_eq_image_range (b : ℕ) (hb : ∀ g : G, orderOf g ≤ b) :
    cyclicCarriers G = (Finset.univ.erase 1).image
      (fun g : G => (Finset.range b).image (fun n => g ^ n)) := by
  unfold cyclicCarriers
  apply Finset.image_congr
  intro g _
  exact powersCarrier_eq_range_image g b (hb g)

end FiniteCyclicSubgroups
