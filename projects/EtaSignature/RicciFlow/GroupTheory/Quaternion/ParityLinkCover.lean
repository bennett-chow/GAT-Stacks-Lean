/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.ParityLinkGenerators

/-! # The actual cyclic cover of the effective parity-linked group

The subgroups are descended right preimages, with concrete generators on the
free domain. The common subgroup remains a cover member when `n = 1`.
-/

namespace QuaternionGroup.ParityLink

/-- The common descended subgroup K. -/
def centralCyclicSubgroup (m n : ℕ) : Subgroup (Effective m n) :=
  descendedSubgroup m n (centralSubgroup n)

/-- The descended rotation subgroup A. -/
def rotationCyclicSubgroup (m n : ℕ) : Subgroup (Effective m n) :=
  descendedSubgroup m n (rotationSubgroup n)

/-- A descended off-circle subgroup B. -/
def offCyclicSubgroup (m n : ℕ) (i : Fin n) : Subgroup (Effective m n) :=
  descendedSubgroup m n (offSubgroup n i)

/-- The actual rotation and off-circle subgroups of the effective group. -/
def cyclicCoverSubgroup (m n : ℕ) (i : Option (Fin n)) : Subgroup (Effective m n) :=
  descendedSubgroup m n (QuaternionGroup.cyclicCoverSubgroup n i)

private theorem sign_mem_central (n : ℕ) : a (n : ZMod (2 * n)) ∈ centralSubgroup n :=
  Subgroup.mem_zpowers _

private theorem sign_mem_rotation (n : ℕ) : a (n : ZMod (2 * n)) ∈ rotationSubgroup n :=
  centralSubgroup_le_rotation n (sign_mem_central n)

private theorem sign_mem_off (n : ℕ) (i : Fin n) : a (n : ZMod (2 * n)) ∈ offSubgroup n i :=
  centralSubgroup_le_off n i (sign_mem_central n)

private theorem sign_mem_cover (n : ℕ) (i : Option (Fin n)) :
    a (n : ZMod (2 * n)) ∈ QuaternionGroup.cyclicCoverSubgroup n i :=
  centralSubgroup_le_cover n i (sign_mem_central n)

theorem centralCyclicSubgroup_card (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (centralCyclicSubgroup m n) = 2 * m := by
  have h := descendedSubgroup_card_mul_index m n (centralSubgroup n) (sign_mem_central n)
  rw [Subgroup.index_eq_card_div, centralSubgroup_card, show Nat.card (QuaternionGroup n) = 4 * n by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]] at h
  change Nat.card (centralCyclicSubgroup m n) * (4 * n / 2) = 4 * m * n at h
  have hn := NeZero.ne n
  have he : 4 * n / 2 = 2 * n := by omega
  rw [he, ← mul_assoc] at h
  have hc : Nat.card (centralCyclicSubgroup m n) * 2 = 4 * m := Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero hn) h
  omega

theorem rotationCyclicSubgroup_card (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (rotationCyclicSubgroup m n) = 2 * m * n := by
  have h := descendedSubgroup_card_mul_index m n (rotationSubgroup n) (sign_mem_rotation n)
  rw [Subgroup.index_eq_card_div, rotationSubgroup_card,
    show Nat.card (QuaternionGroup n) = 4 * n by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]] at h
  change Nat.card (rotationCyclicSubgroup m n) * (4 * n / (2 * n)) = 4 * m * n at h
  have he : 4 * n / (2 * n) = 2 := by
    rw [show 4 * n = 2 * (2 * n) by omega, Nat.mul_div_cancel]
    exact Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [he] at h
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  calc
    Nat.card (rotationCyclicSubgroup m n) * 2 = 4 * m * n := h
    _ = (2 * m * n) * 2 := by
      change (2 * 2) * m * n = _
      ac_rfl

theorem offCyclicSubgroup_card (m n : ℕ) [NeZero m] [NeZero n] (i : Fin n) :
    Nat.card (offCyclicSubgroup m n i) = 4 * m := by
  have h := descendedSubgroup_card_mul_index m n (offSubgroup n i) (sign_mem_off n i)
  rw [Subgroup.index_eq_card_div, offSubgroup_card, show Nat.card (QuaternionGroup n) = 4 * n by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]] at h
  change Nat.card (offCyclicSubgroup m n i) * (4 * n / 4) = 4 * m * n at h
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne n)) h

theorem zpowers_centralClass (m n : ℕ) [NeZero m] [NeZero n] :
    Subgroup.zpowers (centralClass m n) = centralCyclicSubgroup m n := by
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (centralClass_mem_descended m n))
  change Nat.card (centralCyclicSubgroup m n) ≤ _
  rw [Nat.card_zpowers, orderOf_centralClass, centralCyclicSubgroup_card]

theorem zpowers_rotationClass (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : m.Coprime n) :
    Subgroup.zpowers (rotationClass m n) = rotationCyclicSubgroup m n := by
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (rotationClass_mem_descended m n))
  change Nat.card (rotationCyclicSubgroup m n) ≤ _
  rw [Nat.card_zpowers, orderOf_rotationClass m n hm hcop, rotationCyclicSubgroup_card]

theorem zpowers_offClass (m n : ℕ) [NeZero m] [NeZero n] (hm : Even m) (i : Fin n) :
    Subgroup.zpowers (offClass m n i) = offCyclicSubgroup m n i := by
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (offClass_mem_descended m n i))
  change Nat.card (offCyclicSubgroup m n i) ≤ _
  rw [Nat.card_zpowers, orderOf_offClass m n hm, offCyclicSubgroup_card]

instance centralCyclicSubgroup_isCyclic (m n : ℕ) [NeZero m] [NeZero n] :
    IsCyclic (centralCyclicSubgroup m n) := by
  rw [← zpowers_centralClass]
  infer_instance

theorem rotationCyclicSubgroup_isCyclic (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (hcop : m.Coprime n) : IsCyclic (rotationCyclicSubgroup m n) := by
  rw [← zpowers_rotationClass m n hm hcop]
  infer_instance

theorem offCyclicSubgroup_isCyclic (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Even m) (i : Fin n) : IsCyclic (offCyclicSubgroup m n i) := by
  rw [← zpowers_offClass m n hm]
  infer_instance

theorem cyclicCoverSubgroup_none (m n : ℕ) :
    cyclicCoverSubgroup m n none = rotationCyclicSubgroup m n := rfl

theorem cyclicCoverSubgroup_some (m n : ℕ) (i : Fin n) :
    cyclicCoverSubgroup m n (some i) = offCyclicSubgroup m n i := rfl

/-- Every effective element lies in one of the actual descended subgroups. -/
theorem mem_cyclicCoverSubgroup (m n : ℕ) [NeZero n] (g : Effective m n) :
    ∃ i : Option (Fin n), g ∈ cyclicCoverSubgroup m n i := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨i, hi⟩ := QuaternionGroup.mem_cyclicCoverSubgroup n g.val.2
    exact ⟨i, Subgroup.mem_map.mpr ⟨g, hi, rfl⟩⟩

theorem centralCyclicSubgroup_le_cover (m n : ℕ) (i : Option (Fin n)) :
    centralCyclicSubgroup m n ≤ cyclicCoverSubgroup m n i :=
  Subgroup.map_mono (Subgroup.comap_mono (centralSubgroup_le_cover n i))

/-- Distinct indexed subgroups intersect exactly in the common subgroup. -/
theorem cyclicCoverSubgroup_inf (m n : ℕ) [NeZero n] (i j : Option (Fin n)) (hij : i ≠ j) :
    cyclicCoverSubgroup m n i ⊓ cyclicCoverSubgroup m n j = centralCyclicSubgroup m n := by
  rw [cyclicCoverSubgroup, cyclicCoverSubgroup, ← descendedSubgroup_inf m n _ _
    (sign_mem_cover n i) (sign_mem_cover n j), QuaternionGroup.cyclicCoverSubgroup_inf n i j hij]
  rfl

end QuaternionGroup.ParityLink
