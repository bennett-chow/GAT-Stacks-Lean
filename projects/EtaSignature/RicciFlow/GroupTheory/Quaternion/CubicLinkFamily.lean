/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.CubicLink
import RicciFlow.GroupTheory.Quaternion.TetrahedralLinkFamily

/-! # The parameter change from the broader cubic link to the accepted family -/

namespace BinaryTetrahedral.CubicLink

private theorem cast_character {a b : ℕ} (ha : 3 ∣ a) (hb : 3 ∣ b)
    (h : a = b) (x : ZMod a) :
    ZMod.castHom hb (ZMod 3) (ZMod.ringEquivCongr h x) =
      ZMod.castHom ha (ZMod 3) x := by
  subst b
  simp only [ZMod.ringEquivCongr_refl_apply]

/-- At `m = 3n`, the actual raw links are identified by the canonical residue cast. -/
def rawFamilyEquiv (n : ℕ) : subgroup (3 * n) ≃* TetrahedralLinkFamily.subgroup n where
  toFun g := ⟨(Multiplicative.ofAdd
    (ZMod.ringEquivCongr (by omega : 6 * (3 * n) = 18 * n) g.val.1.toAdd), g.val.2), by
      change Multiplicative.ofAdd (ZMod.castHom (by omega) (ZMod 3)
        (ZMod.ringEquivCongr (by omega) g.val.1.toAdd)) = cubicCharacter g.val.2
      rw [cast_character (by omega)]
      exact g.property⟩
  invFun g := ⟨(Multiplicative.ofAdd
    (ZMod.ringEquivCongr (by omega : 18 * n = 6 * (3 * n)) g.val.1.toAdd), g.val.2), by
      change Multiplicative.ofAdd (ZMod.castHom (by omega) (ZMod 3)
        (ZMod.ringEquivCongr (by omega) g.val.1.toAdd)) = cubicCharacter g.val.2
      rw [cast_character (by omega)]
      exact g.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · change Multiplicative.ofAdd (ZMod.ringEquivCongr _
        (ZMod.ringEquivCongr _ g.val.1.toAdd)) = g.val.1
      rw [ZMod.ringEquivCongr_ringEquivCongr_apply, ZMod.ringEquivCongr_refl_apply]
      rfl
    · rfl
  right_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · change Multiplicative.ofAdd (ZMod.ringEquivCongr _
        (ZMod.ringEquivCongr _ g.val.1.toAdd)) = g.val.1
      rw [ZMod.ringEquivCongr_ringEquivCongr_apply, ZMod.ringEquivCongr_refl_apply]
      rfl
    · rfl
  map_mul' a b := by
    apply Subtype.ext
    apply Prod.ext
    · change Multiplicative.ofAdd (ZMod.ringEquivCongr _ (a.val.1.toAdd + b.val.1.toAdd)) = _
      rw [map_add]
      rfl
    · rfl

/-- The equivalence changes only the cyclic modulus by its canonical equality. -/
@[simp] theorem rawFamilyEquiv_fst (n : ℕ) (g : subgroup (3 * n)) :
    (rawFamilyEquiv n g).val.1.toAdd =
      ZMod.ringEquivCongr (by omega : 6 * (3 * n) = 18 * n) g.val.1.toAdd := rfl

/-- The actual right quaternion is unchanged. -/
@[simp] theorem rawFamilyEquiv_snd (n : ℕ) (g : subgroup (3 * n)) :
    (rawFamilyEquiv n g).val.2 = g.val.2 := rfl

/-- The parameter change preserves the actual diagonal pair. -/
@[simp] theorem rawFamilyEquiv_diagonal (n : ℕ) :
    rawFamilyEquiv n (diagonal (3 * n)) = TetrahedralLinkFamily.diagonal n := by
  apply Subtype.ext
  apply Prod.ext
  · change Multiplicative.ofAdd (ZMod.ringEquivCongr _ (3 * ((3 * n : ℕ) : ZMod (6 * (3 * n))))) =
      Multiplicative.ofAdd (9 * n : ZMod _)
    simp only [map_mul, map_ofNat, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  · rfl

/-- The diagonal subgroups correspond under the actual raw equivalence. -/
theorem rawFamilyEquiv_map_centralKernel (n : ℕ) :
    (centralKernel (3 * n)).map (rawFamilyEquiv n) = TetrahedralLinkFamily.centralKernel n := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (rawFamilyEquiv_diagonal n)
  · rintro (rfl | rfl)
    · exact ⟨1, Or.inl rfl, map_one _⟩
    · exact ⟨diagonal (3 * n), Or.inr rfl, rawFamilyEquiv_diagonal n⟩

/-- The actual effective quotients agree at `m = 3n`. -/
def effectiveFamilyEquiv (n : ℕ) : Effective (3 * n) ≃* TetrahedralLinkFamily.Effective n :=
  QuotientGroup.congr _ _ (rawFamilyEquiv n) (rawFamilyEquiv_map_centralKernel n)

/-- Quotient transport commutes with the canonical quotient maps. -/
@[simp] theorem effectiveFamilyEquiv_mk (n : ℕ) (g : subgroup (3 * n)) :
    effectiveFamilyEquiv n (QuotientGroup.mk g) = QuotientGroup.mk (rawFamilyEquiv n g) := rfl

end BinaryTetrahedral.CubicLink
