/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! # The cyclic cover of a generalized quaternion group

The distinguished order-two subgroup is common to the rotation subgroup and
the `n` off-circle subgroups. For `n = 1` the rotation subgroup equals this
common subgroup; no maximality or full-center assertion is made.
-/

namespace QuaternionGroup

/-- The actual cyclic rotation subgroup. -/
def rotationSubgroup (n : ℕ) : Subgroup (QuaternionGroup n) := Subgroup.zpowers (a 1)

/-- The distinguished central sign subgroup. -/
def centralSubgroup (n : ℕ) : Subgroup (QuaternionGroup n) := Subgroup.zpowers (a n)

/-- The off-circle cyclic subgroup indexed without repeating opposite generators. -/
def offSubgroup (n : ℕ) (i : Fin n) : Subgroup (QuaternionGroup n) :=
  Subgroup.zpowers (xa (i.val : ZMod (2 * n)))

/-- The rotation subgroup, followed by the off-circle subgroups. -/
def cyclicCoverSubgroup (n : ℕ) : Option (Fin n) → Subgroup (QuaternionGroup n)
  | none => rotationSubgroup n
  | some i => offSubgroup n i

theorem orderOf_centralSign (n : ℕ) [NeZero n] :
    orderOf (a (n : ZMod (2 * n))) = 2 := by
  rw [← xa_sq (0 : ZMod (2 * n)), orderOf_pow, orderOf_xa]
  norm_num

theorem centralSign_ne_one (n : ℕ) [NeZero n] : (a (n : ZMod (2 * n))) ≠ 1 := by
  intro h
  have ho := orderOf_centralSign n
  rw [h, orderOf_one] at ho
  omega

theorem rotationSubgroup_card (n : ℕ) : Nat.card (rotationSubgroup n) = 2 * n := by
  rw [rotationSubgroup, Nat.card_zpowers, orderOf_a_one]

theorem centralSubgroup_card (n : ℕ) [NeZero n] : Nat.card (centralSubgroup n) = 2 := by
  rw [centralSubgroup, Nat.card_zpowers, orderOf_centralSign]

theorem offSubgroup_card (n : ℕ) [NeZero n] (i : Fin n) :
    Nat.card (offSubgroup n i) = 4 := by
  rw [offSubgroup, Nat.card_zpowers, orderOf_xa]

theorem mem_rotationSubgroup (n : ℕ) [NeZero n] (g : QuaternionGroup n) :
    g ∈ rotationSubgroup n ↔ ∃ t, g = a t := by
  rw [rotationSubgroup, mem_zpowers_iff_mem_range_orderOf, orderOf_a_one]
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    exact ⟨k, by simpa using hk.symm⟩
  · rintro ⟨t, rfl⟩
    exact Finset.mem_image.mpr ⟨t.val, Finset.mem_range.mpr t.val_lt, by simp⟩

theorem mem_centralSubgroup (n : ℕ) [NeZero n] (g : QuaternionGroup n) :
    g ∈ centralSubgroup n ↔ g = 1 ∨ g = a n := by
  rw [centralSubgroup, mem_zpowers_iff_mem_range_orderOf, orderOf_centralSign]
  simp [Finset.range_add_one, Finset.mem_insert, or_comm]

private theorem xa_pow_three (n : ℕ) (t : ZMod (2 * n)) :
    xa t ^ 3 = xa (t + (n : ZMod (2 * n))) := by
  rw [pow_succ, xa_sq, a_mul_xa]
  congr 1
  have hn : (n : ZMod (2 * n)) + n = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr hn]

theorem mem_offSubgroup (n : ℕ) [NeZero n] (i : Fin n) (g : QuaternionGroup n) :
    g ∈ offSubgroup n i ↔
      g = 1 ∨ g = a n ∨ g = xa i.val ∨ g = xa (i.val + n) := by
  rw [offSubgroup, mem_zpowers_iff_mem_range_orderOf, orderOf_xa]
  simp [Finset.range_add_one, Finset.mem_insert, xa_pow_three, or_comm, or_left_comm, or_assoc]

theorem centralSubgroup_le_rotation (n : ℕ) : centralSubgroup n ≤ rotationSubgroup n := by
  apply Subgroup.zpowers_le.mpr
  exact a_one_pow n ▸ (rotationSubgroup n).pow_mem (Subgroup.mem_zpowers _) n

theorem centralSubgroup_le_off (n : ℕ) (i : Fin n) :
    centralSubgroup n ≤ offSubgroup n i := by
  apply Subgroup.zpowers_le.mpr
  exact xa_sq (i.val : ZMod (2 * n)) ▸
    (offSubgroup n i).pow_mem (Subgroup.mem_zpowers _) 2

theorem centralSubgroup_le_cover (n : ℕ) (i : Option (Fin n)) :
    centralSubgroup n ≤ cyclicCoverSubgroup n i := by
  cases i with
  | none => exact centralSubgroup_le_rotation n
  | some i => exact centralSubgroup_le_off n i

private theorem cast_fin_eq (n : ℕ) (i j : Fin n)
    (h : (i.val : ZMod (2 * n)) = j.val) : i = j := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val < 2 * n),
    Nat.mod_eq_of_lt (by omega : j.val < 2 * n)] at hv
  exact Fin.ext hv

private theorem cast_fin_ne_add (n : ℕ) (i j : Fin n) :
    (i.val : ZMod (2 * n)) ≠ j.val + n := by
  intro h
  have hv := congrArg ZMod.val h
  rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : i.val < 2 * n),
    Nat.mod_eq_of_lt (by omega : j.val + n < 2 * n)] at hv
  omega

theorem rotationSubgroup_inf_off (n : ℕ) [NeZero n] (i : Fin n) :
    rotationSubgroup n ⊓ offSubgroup n i = centralSubgroup n := by
  apply le_antisymm
  · intro g hg
    obtain ⟨t, rfl⟩ := (mem_rotationSubgroup n g).mp hg.1
    rcases (mem_offSubgroup n i (a t)).mp hg.2 with h | h | h | h
    · exact (mem_centralSubgroup n _).mpr (Or.inl h)
    · exact (mem_centralSubgroup n _).mpr (Or.inr h)
    · cases h
    · cases h
  · exact le_inf (centralSubgroup_le_rotation n) (centralSubgroup_le_off n i)

theorem offSubgroup_inf (n : ℕ) [NeZero n] (i j : Fin n) (hij : i ≠ j) :
    offSubgroup n i ⊓ offSubgroup n j = centralSubgroup n := by
  apply le_antisymm
  · intro g hg
    rcases (mem_offSubgroup n i g).mp hg.1 with h | h | h | h
    · exact (mem_centralSubgroup n _).mpr (Or.inl h)
    · exact (mem_centralSubgroup n _).mpr (Or.inr h)
    all_goals
      subst g
      rcases (mem_offSubgroup n j _).mp hg.2 with h | h | h | h
      · cases h
      · cases h
      · first
        | exact False.elim (hij (cast_fin_eq n i j (xa.inj h)))
        | exact False.elim (cast_fin_ne_add n j i (xa.inj h).symm)
      · first
        | exact False.elim (cast_fin_ne_add n i j (xa.inj h))
        | exact False.elim (hij (cast_fin_eq n i j (add_right_cancel (xa.inj h))))
  · exact le_inf (centralSubgroup_le_off n i) (centralSubgroup_le_off n j)

theorem cyclicCoverSubgroup_inf (n : ℕ) [NeZero n] (i j : Option (Fin n)) (hij : i ≠ j) :
    cyclicCoverSubgroup n i ⊓ cyclicCoverSubgroup n j = centralSubgroup n := by
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hij rfl)
    | some j => exact rotationSubgroup_inf_off n j
  | some i =>
    cases j with
    | none => simpa only [cyclicCoverSubgroup, inf_comm] using rotationSubgroup_inf_off n i
    | some j => exact offSubgroup_inf n i j (fun h => hij (congrArg some h))

theorem mem_cyclicCoverSubgroup (n : ℕ) [NeZero n] (g : QuaternionGroup n) :
    ∃ i, g ∈ cyclicCoverSubgroup n i := by
  cases g with
  | a t => exact ⟨none, (mem_rotationSubgroup n _).mpr ⟨t, rfl⟩⟩
  | xa t =>
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    by_cases ht : t.val < n
    · refine ⟨some ⟨t.val, ht⟩, (mem_offSubgroup n _ _).mpr (Or.inr (Or.inr (Or.inl ?_)))⟩
      simp
    · have hv : t.val - n < n := by have := t.val_lt; omega
      refine ⟨some ⟨t.val - n, hv⟩,
        (mem_offSubgroup n _ _).mpr (Or.inr (Or.inr (Or.inr ?_)))⟩
      congr 1
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

end QuaternionGroup
