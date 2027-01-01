/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.ParityLinkCard

/-! # Descent of right subgroups in the parity-linked quaternion quotient

Only subgroups containing the central sign descend with a well-defined test
on the right coordinate. The constructions use the actual fiber product and
the existing effective quotient.
-/

namespace QuaternionGroup.ParityLink

/-- The right projection of the raw fiber product. -/
def rightProjection (m n : ℕ) : subgroup m n →* QuaternionGroup n :=
  (MonoidHom.snd _ _).comp (subgroup m n).subtype

theorem rightProjection_surjective (m n : ℕ) : Function.Surjective (rightProjection m n) := by
  intro q
  let k := (QuaternionGroup.parity n q).toAdd.val
  refine ⟨⟨(Multiplicative.ofAdd (k : ZMod (4 * m)), q), ?_⟩, rfl⟩
  change Multiplicative.ofAdd
    (ZMod.castHom (by omega : 2 ∣ 4 * m) (ZMod 2) (k : ZMod (4 * m))) = _
  rw [map_natCast]
  exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val _)

/-- Image in the effective group of the preimage of an actual right subgroup. -/
def descendedSubgroup (m n : ℕ) (D : Subgroup (QuaternionGroup n)) : Subgroup (Effective m n) :=
  (D.comap (rightProjection m n)).map (QuotientGroup.mk' (centralKernel m n))

private theorem kernel_le_preimage (m n : ℕ) (D : Subgroup (QuaternionGroup n))
    (hD : a (n : ZMod (2 * n)) ∈ D) : centralKernel m n ≤ D.comap (rightProjection m n) := by
  rintro g (rfl | rfl)
  · exact D.one_mem
  · exact hD

/-- The quotient preimage is exactly the original right-coordinate condition. -/
theorem comap_descendedSubgroup (m n : ℕ) (D : Subgroup (QuaternionGroup n))
    (hD : a (n : ZMod (2 * n)) ∈ D) :
    (descendedSubgroup m n D).comap (QuotientGroup.mk' (centralKernel m n)) =
      D.comap (rightProjection m n) := by
  rw [descendedSubgroup, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_eq_left.mpr (kernel_le_preimage m n D hD)]

/-- Membership does not depend on the chosen raw representative. -/
theorem mk_mem_descendedSubgroup (m n : ℕ) (D : Subgroup (QuaternionGroup n))
    (hD : a (n : ZMod (2 * n)) ∈ D) (g : subgroup m n) :
    QuotientGroup.mk' (centralKernel m n) g ∈ descendedSubgroup m n D ↔ g.val.2 ∈ D := by
  change g ∈ (descendedSubgroup m n D).comap _ ↔ _
  rw [comap_descendedSubgroup m n D hD]
  rfl

/-- Descent preserves these intersections because both preimages contain the kernel. -/
theorem descendedSubgroup_inf (m n : ℕ) (D E : Subgroup (QuaternionGroup n))
    (hD : a (n : ZMod (2 * n)) ∈ D) (hE : a (n : ZMod (2 * n)) ∈ E) :
    descendedSubgroup m n (D ⊓ E) = descendedSubgroup m n D ⊓ descendedSubgroup m n E := by
  apply Subgroup.comap_injective (QuotientGroup.mk'_surjective (centralKernel m n))
  rw [Subgroup.comap_inf, comap_descendedSubgroup m n D hD,
    comap_descendedSubgroup m n E hE, comap_descendedSubgroup m n (D ⊓ E) ⟨hD, hE⟩,
    Subgroup.comap_inf]

/-- The descended subgroup has the same index as its actual right subgroup. -/
theorem descendedSubgroup_index (m n : ℕ) (D : Subgroup (QuaternionGroup n))
    (hD : a (n : ZMod (2 * n)) ∈ D) : (descendedSubgroup m n D).index = D.index := by
  rw [descendedSubgroup, Subgroup.index_map, QuotientGroup.ker_mk',
    sup_eq_left.mpr (kernel_le_preimage m n D hD),
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective (centralKernel m n)),
    Subgroup.index_top, mul_one,
    Subgroup.index_comap_of_surjective D (rightProjection_surjective m n)]

/-- The actual descended order, obtained from its index and the effective group order. -/
theorem descendedSubgroup_card_mul_index (m n : ℕ) [NeZero m] [NeZero n]
    (D : Subgroup (QuaternionGroup n))
    (hD : a (n : ZMod (2 * n)) ∈ D) : Nat.card (descendedSubgroup m n D) * D.index = 4 * m * n := by
  rw [← descendedSubgroup_index m n D hD, Subgroup.card_mul_index, effective_card]

end QuaternionGroup.ParityLink
