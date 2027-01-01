/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralCharacterReversal
import RicciFlow.GroupTheory.Quaternion.CubicLink

/-! # The actual inverse-character cubic link

The left character equals the inverse of the fixed right cubic character.
The concrete quaternion coordinate automorphism identifies this fiber product
and its diagonal-sign quotient with the accepted normalized cubic link.
-/

open scoped Quaternion

namespace BinaryTetrahedral.CubicInverseLink

/-- The actual inverse-character fiber product in `C(6m) × T*`. -/
def subgroup (m : ℕ) : Subgroup (Multiplicative (ZMod (6 * m)) × Group) :=
  ((CubicLink.circleCharacter m).comp (MonoidHom.fst _ _)).eqLocus
    ((cubicCharacter⁻¹).comp (MonoidHom.snd _ _))

instance decidableMem (m : ℕ) :
    DecidablePred (fun g : Multiplicative (ZMod (6 * m)) × Group => g ∈ subgroup m) :=
  fun g => inferInstanceAs (Decidable (CubicLink.circleCharacter m g.1 = (cubicCharacter g.2)⁻¹))

/-- Reversing the actual right quaternion's cubic character normalizes the link. -/
def rawEquiv (m : ℕ) : subgroup m ≃* CubicLink.subgroup m where
  toFun g := ⟨(g.val.1, characterReversal g.val.2), by
    change CubicLink.circleCharacter m g.val.1 = cubicCharacter (characterReversal g.val.2)
    rw [cubicCharacter_characterReversal]
    exact g.property⟩
  invFun g := ⟨(g.val.1, characterReversal g.val.2), by
    change CubicLink.circleCharacter m g.val.1 = (cubicCharacter (characterReversal g.val.2))⁻¹
    rw [cubicCharacter_characterReversal, inv_inv]
    exact g.property⟩
  left_inv g := by
    apply Subtype.ext
    exact Prod.ext rfl (characterReversal_involutive g.val.2)
  right_inv g := by
    apply Subtype.ext
    exact Prod.ext rfl (characterReversal_involutive g.val.2)
  map_mul' g h := by
    apply Subtype.ext
    exact Prod.ext rfl (map_mul characterReversal g.val.2 h.val.2)

/-- Forward transport fixes the left coordinate and reverses the right character. -/
theorem rawEquiv_apply_val (m : ℕ) (g : subgroup m) :
    (rawEquiv m g).val = (g.val.1, characterReversal g.val.2) := rfl

/-- Inverse transport uses the same explicit involution on the right quaternion. -/
theorem rawEquiv_symm_apply_val (m : ℕ) (g : CubicLink.subgroup m) :
    ((rawEquiv m).symm g).val = (g.val.1, characterReversal g.val.2) := rfl

/-- The actual diagonal pair of negative units in the inverse-character link. -/
def diagonal (m : ℕ) : subgroup m :=
  (rawEquiv m).symm (CubicLink.diagonal m)

/-- The diagonal has the specified ambient cyclic and quaternion coordinates. -/
theorem diagonal_val (m : ℕ) :
    (diagonal m).val = (Multiplicative.ofAdd (3 * m : ZMod (6 * m)), centralSign) := by
  change (_, characterReversal centralSign) = _
  rw [characterReversal_centralSign]
  rfl

/-- The actual raw equivalence preserves the diagonal sign. -/
theorem rawEquiv_diagonal (m : ℕ) : rawEquiv m (diagonal m) = CubicLink.diagonal m :=
  (rawEquiv m).apply_symm_apply _

/-- The actual diagonal sign has order two. -/
theorem diagonal_mul_self (m : ℕ) : diagonal m * diagonal m = 1 := by
  apply (rawEquiv m).injective
  rw [map_mul, rawEquiv_diagonal, map_one, CubicLink.diagonal_mul_self]

/-- The actual diagonal sign is nontrivial. -/
theorem diagonal_ne_one (m : ℕ) : diagonal m ≠ 1 := by
  intro h
  apply CubicLink.diagonal_ne_one m
  simpa only [rawEquiv_diagonal, map_one] using congrArg (rawEquiv m) h

/-- The diagonal sign subgroup, pulled back along the concrete raw equivalence. -/
def centralKernel (m : ℕ) : Subgroup (subgroup m) :=
  (CubicLink.centralKernel m).comap (rawEquiv m).toMonoidHom

/-- Kernel membership means exactly the identity or the actual diagonal sign. -/
theorem mem_centralKernel_iff (m : ℕ) (g : subgroup m) :
    g ∈ centralKernel m ↔ g = 1 ∨ g = diagonal m := by
  change rawEquiv m g = 1 ∨ rawEquiv m g = CubicLink.diagonal m ↔ _
  rw [← map_one (rawEquiv m), ← rawEquiv_diagonal]
  simp only [(rawEquiv m).injective.eq_iff]

instance decidableMemCentralKernel (m : ℕ) :
    DecidablePred (fun g : subgroup m => g ∈ centralKernel m) :=
  fun g => decidable_of_iff (g = 1 ∨ g = diagonal m) (mem_centralKernel_iff m g).symm

instance centralKernel_normal (m : ℕ) : (centralKernel m).Normal :=
  inferInstanceAs ((CubicLink.centralKernel m).comap (rawEquiv m).toMonoidHom).Normal

private theorem coordinateRelation_iff (m : ℕ) (a b : subgroup m) :
    (a = b ∨ (b.val.1 = a.val.1 * Multiplicative.ofAdd (3 * m : ZMod (6 * m)) ∧
      (b.val.2.val : ℍ[ℚ]) = -(a.val.2.val : ℍ[ℚ]))) ↔
      QuotientGroup.leftRel (centralKernel m) a b := by
  rw [QuotientGroup.leftRel_apply, mem_centralKernel_iff]
  rw [inv_mul_eq_one, inv_mul_eq_iff_eq_mul]
  apply or_congr_right
  rw [Subtype.ext_iff]
  change _ ↔ b.val = a.val * (diagonal m).val
  rw [diagonal_val, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  change _ ↔ (_ ∧ (b.val.2.val : ℍ[ℚ]) = (a.val.2.val : ℍ[ℚ]) * (-1))
  rw [mul_neg_one]
  rfl

/-- Decide the canonical quotient relation using equality or explicit coordinate signs. -/
instance (priority := 2000) decidableRelCentralKernel (m : ℕ) :
    DecidableRel (QuotientGroup.leftRel (centralKernel m)).r := by
  letI : DecidableEq ℍ[ℚ] := (Quaternion.equivProd ℚ).decidableEq
  exact fun a b => decidable_of_iff
    (a = b ∨ (b.val.1 = a.val.1 * Multiplicative.ofAdd (3 * m : ZMod (6 * m)) ∧
      (b.val.2.val : ℍ[ℚ]) = -(a.val.2.val : ℍ[ℚ]))) (coordinateRelation_iff m a b)

/-- The actual effective quotient by the diagonal pair of negative units. -/
abbrev Effective (m : ℕ) := subgroup m ⧸ centralKernel m

/-- Quotient equality uses the proved coordinate relation directly. -/
instance (priority := 2000) decidableEqEffective (m : ℕ) : DecidableEq (Effective m) :=
  @Quotient.decidableEq _ (QuotientGroup.leftRel (centralKernel m)) (decidableRelCentralKernel m)

/-- The concrete raw equivalence maps the actual diagonal subgroups onto each other. -/
theorem rawEquiv_map_centralKernel (m : ℕ) :
    (centralKernel m).map (rawEquiv m) = CubicLink.centralKernel m := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hg
    refine ⟨(rawEquiv m).symm g, ?_, (rawEquiv m).apply_symm_apply g⟩
    change rawEquiv m ((rawEquiv m).symm g) ∈ CubicLink.centralKernel m
    simpa only [MulEquiv.apply_symm_apply] using hg

/-- The actual inverse-character and normalized effective quotients are isomorphic. -/
def effectiveEquiv (m : ℕ) : Effective m ≃* CubicLink.Effective m :=
  QuotientGroup.congr _ _ (rawEquiv m) (rawEquiv_map_centralKernel m)

/-- Forward quotient transport acts on the specified actual raw representatives. -/
theorem effectiveEquiv_mk (m : ℕ) (g : subgroup m) :
    effectiveEquiv m (QuotientGroup.mk g) = QuotientGroup.mk (rawEquiv m g) := rfl

/-- Inverse quotient transport acts by the inverse actual raw equivalence. -/
theorem effectiveEquiv_symm_mk (m : ℕ) (g : CubicLink.subgroup m) :
    (effectiveEquiv m).symm (QuotientGroup.mk g) =
      QuotientGroup.mk ((rawEquiv m).symm g) := rfl

/-- The raw inverse-character link has order `48m`. -/
theorem raw_card (m : ℕ) [NeZero m] : Nat.card (subgroup m) = 48 * m := by
  rw [Nat.card_congr (rawEquiv m).toEquiv, CubicLink.raw_card]

/-- The actual diagonal subgroup has two elements. -/
theorem centralKernel_card (m : ℕ) : Nat.card (centralKernel m) = 2 := by
  have h : (centralKernel m : Set (subgroup m)) = {1, diagonal m} := by
    ext g
    exact mem_centralKernel_iff m g
  change (centralKernel m : Set (subgroup m)).ncard = 2
  rw [h]
  exact Set.ncard_pair (diagonal_ne_one m).symm

/-- The effective inverse-character link has order `24m`. -/
theorem effective_card (m : ℕ) [NeZero m] : Nat.card (Effective m) = 24 * m := by
  rw [Nat.card_congr (effectiveEquiv m).toEquiv, CubicLink.effective_card]

end BinaryTetrahedral.CubicInverseLink
