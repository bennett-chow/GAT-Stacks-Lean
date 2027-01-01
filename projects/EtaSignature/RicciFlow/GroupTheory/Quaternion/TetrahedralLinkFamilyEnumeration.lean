/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamily

/-! # Canonical representatives of the linked tetrahedral quotient

Exactly one of a raw pair and its diagonal-sign translate has left residue in
[0,9n). Mapping this transversal injectively avoids quadratic quotient deduplication.
-/

namespace BinaryTetrahedral.TetrahedralLinkFamily

variable (n : ℕ) [NeZero n]

/-- The canonical half-interval transversal in the actual raw fiber product. -/
abbrev Representatives := {g : subgroup n // g.val.1.toAdd.val < 9 * n}

instance representativesFintype : Fintype (Representatives n) :=
  inferInstanceAs (Fintype {g : subgroup n // g.val.1.toAdd.val < 9 * n})

private theorem shifted_val (g : subgroup n) :
    (g * diagonal n).val.1.toAdd.val = (g.val.1.toAdd.val + 9 * n) % (18 * n) := by
  change (g.val.1.toAdd + (9 * n : ZMod (18 * n))).val = _
  have hc : (9 * n : ZMod (18 * n)) = ((9 * n : ℕ) : ZMod (18 * n)) := by
    push_cast
    rfl
  rw [hc, ZMod.val_add, ZMod.val_natCast]
  have hn := NeZero.pos n
  rw [Nat.mod_eq_of_lt (show 9 * n < 18 * n by omega)]

private theorem shifted_lt (g : subgroup n) (hg : ¬ g.val.1.toAdd.val < 9 * n) :
    (g * diagonal n).val.1.toAdd.val < 9 * n := by
  rw [shifted_val]
  have hv := ZMod.val_lt g.val.1.toAdd
  have hn := NeZero.pos n
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem representatives_injective :
    Function.Injective (fun g : Representatives n => (QuotientGroup.mk g.val : Effective n)) := by
  intro a b h
  have hr := Quotient.exact h
  change QuotientGroup.leftRel (centralKernel n) a.val b.val at hr
  rw [QuotientGroup.leftRel_apply] at hr
  change a.val⁻¹ * b.val = 1 ∨ a.val⁻¹ * b.val = diagonal n at hr
  rw [inv_mul_eq_one, inv_mul_eq_iff_eq_mul] at hr
  rcases hr with h | h
  · exact Subtype.ext h
  · have hb := b.property
    rw [h, shifted_val] at hb
    have ha := a.property
    rw [Nat.mod_eq_of_lt (by omega)] at hb
    omega

private theorem representatives_surjective :
    Function.Surjective (fun g : Representatives n => (QuotientGroup.mk g.val : Effective n)) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    by_cases hg : g.val.1.toAdd.val < 9 * n
    · exact ⟨⟨g, hg⟩, rfl⟩
    · refine ⟨⟨g * diagonal n, shifted_lt n g hg⟩, ?_⟩
      have hd : (QuotientGroup.mk (diagonal n) : Effective n) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
      change (QuotientGroup.mk (g * diagonal n) : Effective n) = QuotientGroup.mk g
      rw [QuotientGroup.mk_mul, hd, mul_one]

/-- Enumerate the same canonical quotient through its unique half-interval representatives. -/
instance (priority := 2000) effectiveFintype : Fintype (Effective n) :=
  Fintype.ofBijective (fun g : Representatives n => (QuotientGroup.mk g.val : Effective n))
    ⟨representatives_injective n, representatives_surjective n⟩

end BinaryTetrahedral.TetrahedralLinkFamily
