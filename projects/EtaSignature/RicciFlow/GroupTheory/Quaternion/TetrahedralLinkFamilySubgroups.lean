/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamilyCard

/-! # Descent of right subgroups in the linked tetrahedral quotient

Only subgroups containing the central sign descend with a well-defined test
on the right coordinate. The constructions use the actual fiber product and
the existing effective quotient.
-/

namespace BinaryTetrahedral.TetrahedralLinkFamily

/-- The right projection of the raw fiber product. -/
def rightProjection (n : ℕ) : subgroup n →* Group :=
  (MonoidHom.snd _ _).comp (subgroup n).subtype

theorem rightProjection_surjective (n : ℕ) : Function.Surjective (rightProjection n) := by
  intro q
  let k := (cubicCharacter q).toAdd.val
  refine ⟨⟨(Multiplicative.ofAdd (k : ZMod (18 * n)), q), ?_⟩, rfl⟩
  change Multiplicative.ofAdd
    (ZMod.castHom (by omega : 3 ∣ 18 * n) (ZMod 3) (k : ZMod (18 * n))) = _
  rw [map_natCast]
  exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _)

/-- Image in the effective group of the preimage of an actual right subgroup. -/
def descendedSubgroup (n : ℕ) (D : Subgroup Group) : Subgroup (Effective n) :=
  (D.comap (rightProjection n)).map (QuotientGroup.mk' (centralKernel n))

private theorem kernel_le_preimage (n : ℕ) (D : Subgroup Group)
    (hD : centralSign ∈ D) : centralKernel n ≤ D.comap (rightProjection n) := by
  rintro g (rfl | rfl)
  · exact D.one_mem
  · exact hD

/-- The quotient preimage is exactly the original right-coordinate condition. -/
theorem comap_descendedSubgroup (n : ℕ) (D : Subgroup Group)
    (hD : centralSign ∈ D) :
    (descendedSubgroup n D).comap (QuotientGroup.mk' (centralKernel n)) =
      D.comap (rightProjection n) := by
  rw [descendedSubgroup, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_eq_left.mpr (kernel_le_preimage n D hD)]

/-- Membership does not depend on the chosen raw representative. -/
theorem mk_mem_descendedSubgroup (n : ℕ) (D : Subgroup Group)
    (hD : centralSign ∈ D) (g : subgroup n) :
    QuotientGroup.mk' (centralKernel n) g ∈ descendedSubgroup n D ↔ g.val.2 ∈ D := by
  change g ∈ (descendedSubgroup n D).comap _ ↔ _
  rw [comap_descendedSubgroup n D hD]
  rfl

/-- Descent preserves these intersections because both preimages contain the kernel. -/
theorem descendedSubgroup_inf (n : ℕ) (D E : Subgroup Group)
    (hD : centralSign ∈ D) (hE : centralSign ∈ E) :
    descendedSubgroup n (D ⊓ E) = descendedSubgroup n D ⊓ descendedSubgroup n E := by
  apply Subgroup.comap_injective (QuotientGroup.mk'_surjective (centralKernel n))
  rw [Subgroup.comap_inf, comap_descendedSubgroup n D hD,
    comap_descendedSubgroup n E hE, comap_descendedSubgroup n (D ⊓ E) ⟨hD, hE⟩,
    Subgroup.comap_inf]

/-- The descended subgroup has the same index as its actual right subgroup. -/
theorem descendedSubgroup_index (n : ℕ) (D : Subgroup Group)
    (hD : centralSign ∈ D) : (descendedSubgroup n D).index = D.index := by
  rw [descendedSubgroup, Subgroup.index_map, QuotientGroup.ker_mk',
    sup_eq_left.mpr (kernel_le_preimage n D hD),
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (centralKernel n)),
    Subgroup.index_top, mul_one,
    Subgroup.index_comap_of_surjective D (rightProjection_surjective n)]

/-- The actual descended order, obtained from its index and the effective group order. -/
theorem descendedSubgroup_card_mul_index (n : ℕ) [NeZero n] (D : Subgroup Group)
    (hD : centralSign ∈ D) : Nat.card (descendedSubgroup n D) * D.index = 72 * n := by
  rw [← descendedSubgroup_index n D hD, Subgroup.card_mul_index, effective_card]

end BinaryTetrahedral.TetrahedralLinkFamily
