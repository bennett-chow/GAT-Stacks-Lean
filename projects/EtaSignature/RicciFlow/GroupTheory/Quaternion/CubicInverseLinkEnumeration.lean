/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.CubicInverseLink

/-! # Canonical representatives of the linked tetrahedral quotient

Exactly one of a raw pair and its diagonal-sign translate has left residue in
[0,3m). Mapping this transversal injectively avoids quadratic quotient deduplication.
-/

namespace BinaryTetrahedral.CubicInverseLink

variable (m : ℕ) [NeZero m]

/-- The canonical half-interval transversal in the actual raw fiber product. -/
abbrev Representatives := {g : subgroup m // g.val.1.toAdd.val < 3 * m}

instance representativesFintype : Fintype (Representatives m) :=
  inferInstanceAs (Fintype {g : subgroup m // g.val.1.toAdd.val < 3 * m})

private theorem shifted_val (g : subgroup m) :
    (g * diagonal m).val.1.toAdd.val = (g.val.1.toAdd.val + 3 * m) % (6 * m) := by
  change (g.val.1 * (diagonal m).val.1).toAdd.val = _
  rw [diagonal_val]
  change (g.val.1.toAdd + (3 * m : ZMod (6 * m))).val = _
  have hc : (3 * m : ZMod (6 * m)) = ((3 * m : ℕ) : ZMod (6 * m)) := by
    push_cast
    rfl
  rw [hc, ZMod.val_add, ZMod.val_natCast]
  have hn := NeZero.pos m
  rw [Nat.mod_eq_of_lt (show 3 * m < 6 * m by omega)]

private theorem shifted_lt (g : subgroup m) (hg : ¬ g.val.1.toAdd.val < 3 * m) :
    (g * diagonal m).val.1.toAdd.val < 3 * m := by
  rw [shifted_val]
  have hv := ZMod.val_lt g.val.1.toAdd
  have hn := NeZero.pos m
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem representatives_injective :
    Function.Injective (fun g : Representatives m => (QuotientGroup.mk g.val : Effective m)) := by
  intro a b h
  have hr := Quotient.exact h
  change QuotientGroup.leftRel (centralKernel m) a.val b.val at hr
  rw [QuotientGroup.leftRel_apply] at hr
  rw [mem_centralKernel_iff] at hr
  rw [inv_mul_eq_one, inv_mul_eq_iff_eq_mul] at hr
  rcases hr with h | h
  · exact Subtype.ext h
  · have hb := b.property
    rw [h, shifted_val] at hb
    have ha := a.property
    rw [Nat.mod_eq_of_lt (by omega)] at hb
    omega

private theorem representatives_surjective :
    Function.Surjective (fun g : Representatives m => (QuotientGroup.mk g.val : Effective m)) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    by_cases hg : g.val.1.toAdd.val < 3 * m
    · exact ⟨⟨g, hg⟩, rfl⟩
    · refine ⟨⟨g * diagonal m, shifted_lt m g hg⟩, ?_⟩
      have hd : (QuotientGroup.mk (diagonal m) : Effective m) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ((mem_centralKernel_iff m _).mpr (Or.inr rfl))
      change (QuotientGroup.mk (g * diagonal m) : Effective m) = QuotientGroup.mk g
      rw [QuotientGroup.mk_mul, hd, mul_one]

/-- Enumerate the same canonical quotient through its unique half-interval representatives. -/
instance (priority := 2000) effectiveFintype : Fintype (Effective m) :=
  Fintype.ofBijective (fun g : Representatives m => (QuotientGroup.mk g.val : Effective m))
    ⟨representatives_injective m, representatives_surjective m⟩

end BinaryTetrahedral.CubicInverseLink
