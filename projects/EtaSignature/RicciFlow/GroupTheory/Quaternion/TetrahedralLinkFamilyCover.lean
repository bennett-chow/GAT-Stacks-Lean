/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilyGenerators

/-! # The seven actual cyclic subgroups of each odd linked tetrahedral group

The descended preimages have their stated orders by the actual effective group
cardinality. The specified classes generate them because their orders agree.
-/

namespace BinaryTetrahedral.TetrahedralLinkFamily

/-- The common descended subgroup K. -/
def centralCyclicSubgroup (n : ℕ) : Subgroup (Effective n) :=
  descendedSubgroup n centralSubgroup

/-- The three descended coordinate subgroups A. -/
def coordinateCyclicSubgroup (n : ℕ) (i : Fin 3) : Subgroup (Effective n) :=
  descendedSubgroup n (coordinateSubgroup i)

/-- The four descended half-integral subgroups B. -/
def halfCyclicSubgroup (n : ℕ) (i : Fin 4) : Subgroup (Effective n) :=
  descendedSubgroup n (halfSubgroup i)

/-- The seven descended subgroups, as actual subgroups of the effective group. -/
def cyclicCoverSubgroup (n : ℕ) (i : Fin 7) : Subgroup (Effective n) :=
  descendedSubgroup n (coverSubgroup i)

private theorem sign_mem_central : centralSign ∈ centralSubgroup :=
  Subgroup.mem_zpowers _

private theorem sign_mem_coordinate (i : Fin 3) : centralSign ∈ coordinateSubgroup i :=
  centralSubgroup_le_coordinateSubgroup i sign_mem_central

private theorem sign_mem_half (i : Fin 4) : centralSign ∈ halfSubgroup i :=
  centralSubgroup_le_halfSubgroup i sign_mem_central

private theorem sign_mem_cover (i : Fin 7) : centralSign ∈ coverSubgroup i :=
  centralSubgroup_le_coverSubgroup i sign_mem_central

theorem centralCyclicSubgroup_card (n : ℕ) [NeZero n] :
    Nat.card (centralCyclicSubgroup n) = 6 * n := by
  have h := descendedSubgroup_card_mul_index n centralSubgroup sign_mem_central
  rw [Subgroup.index_eq_card_div, centralSubgroup_card,
    show Nat.card Group = 24 by rw [Nat.card_eq_fintype_card, BinaryTetrahedral.card]] at h
  change Nat.card (centralCyclicSubgroup n) * (24 / 2) = 72 * n at h
  omega

theorem coordinateCyclicSubgroup_card (n : ℕ) [NeZero n] (i : Fin 3) :
    Nat.card (coordinateCyclicSubgroup n i) = 12 * n := by
  have h := descendedSubgroup_card_mul_index n (coordinateSubgroup i) (sign_mem_coordinate i)
  rw [Subgroup.index_eq_card_div, coordinateSubgroup_card,
    show Nat.card Group = 24 by rw [Nat.card_eq_fintype_card, BinaryTetrahedral.card]] at h
  change Nat.card (coordinateCyclicSubgroup n i) * (24 / 4) = 72 * n at h
  omega

theorem halfCyclicSubgroup_card (n : ℕ) [NeZero n] (i : Fin 4) :
    Nat.card (halfCyclicSubgroup n i) = 18 * n := by
  have h := descendedSubgroup_card_mul_index n (halfSubgroup i) (sign_mem_half i)
  rw [Subgroup.index_eq_card_div, halfSubgroup_card,
    show Nat.card Group = 24 by rw [Nat.card_eq_fintype_card, BinaryTetrahedral.card]] at h
  change Nat.card (halfCyclicSubgroup n i) * (24 / 6) = 72 * n at h
  omega

/-- The concrete central class generates exactly the descended preimage. -/
theorem zpowers_centralClass (n : ℕ) [NeZero n] :
    Subgroup.zpowers (centralClass n) = centralCyclicSubgroup n := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (centralClass_mem_descended n))
  change Nat.card (centralCyclicSubgroup n) ≤ _
  rw [Nat.card_zpowers, orderOf_centralClass, centralCyclicSubgroup_card]

/-- The concrete coordinate class generates exactly the descended preimage. -/
theorem zpowers_coordinateClass (n : ℕ) [NeZero n] (hn : Odd n) (i : Fin 3) :
    Subgroup.zpowers (coordinateClass n i) = coordinateCyclicSubgroup n i := by
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (coordinateClass_mem_descended n i))
  change Nat.card (coordinateCyclicSubgroup n i) ≤ _
  rw [Nat.card_zpowers, orderOf_coordinateClass n hn, coordinateCyclicSubgroup_card]

/-- The concrete half-integral class generates exactly the descended preimage. -/
theorem zpowers_halfClass (n : ℕ) [NeZero n] (i : Fin 4) :
    Subgroup.zpowers (halfClass n i) = halfCyclicSubgroup n i := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (halfClass_mem_descended n i))
  change Nat.card (halfCyclicSubgroup n i) ≤ _
  rw [Nat.card_zpowers, orderOf_halfClass, halfCyclicSubgroup_card]

instance centralCyclicSubgroup_isCyclic (n : ℕ) [NeZero n] :
    IsCyclic (centralCyclicSubgroup n) := by
  rw [← zpowers_centralClass]
  infer_instance

theorem coordinateCyclicSubgroup_isCyclic (n : ℕ) [NeZero n] (hn : Odd n) (i : Fin 3) :
    IsCyclic (coordinateCyclicSubgroup n i) := by
  rw [← zpowers_coordinateClass n hn]
  infer_instance

instance halfCyclicSubgroup_isCyclic (n : ℕ) [NeZero n] (i : Fin 4) :
    IsCyclic (halfCyclicSubgroup n i) := by
  rw [← zpowers_halfClass]
  infer_instance

theorem cyclicCoverSubgroup_castAdd (n : ℕ) (i : Fin 3) :
    cyclicCoverSubgroup n (i.castAdd 4) = coordinateCyclicSubgroup n i := by
  simp only [cyclicCoverSubgroup, coordinateCyclicSubgroup, coverSubgroup_castAdd]

theorem cyclicCoverSubgroup_natAdd (n : ℕ) (i : Fin 4) :
    cyclicCoverSubgroup n (i.natAdd 3) = halfCyclicSubgroup n i := by
  simp only [cyclicCoverSubgroup, halfCyclicSubgroup, coverSubgroup_natAdd]

/-- Every effective element lies in one of the seven actual subgroups. -/
theorem mem_cyclicCoverSubgroup (n : ℕ) (g : Effective n) :
    ∃ i : Fin 7, g ∈ cyclicCoverSubgroup n i := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨i, hi⟩ := mem_coverSubgroup g.val.2
    exact ⟨i, Subgroup.mem_map.mpr ⟨g, hi, rfl⟩⟩

theorem centralCyclicSubgroup_le_cover (n : ℕ) (i : Fin 7) :
    centralCyclicSubgroup n ≤ cyclicCoverSubgroup n i :=
  Subgroup.map_mono (Subgroup.comap_mono (centralSubgroup_le_coverSubgroup i))

/-- Distinct descended subgroups intersect exactly in the common cyclic subgroup. -/
theorem cyclicCoverSubgroup_inf (n : ℕ) (i j : Fin 7) (hij : i ≠ j) :
    cyclicCoverSubgroup n i ⊓ cyclicCoverSubgroup n j = centralCyclicSubgroup n := by
  rw [cyclicCoverSubgroup, cyclicCoverSubgroup, ← descendedSubgroup_inf n _ _
    (sign_mem_cover i) (sign_mem_cover j), coverSubgroup_inf i j hij]
  rfl

end BinaryTetrahedral.TetrahedralLinkFamily
