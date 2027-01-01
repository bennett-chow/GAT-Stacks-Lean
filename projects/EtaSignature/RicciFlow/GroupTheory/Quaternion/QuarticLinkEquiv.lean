/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.QuarticLinkCard
import RicciFlow.GroupTheory.Quotient.CentralComplement

/-! # Executable even-parameter equivalence of quartic and parity links -/

namespace QuaternionGroup.QuarticLink

private def parityComplement (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    Subgroup (ParityLink.subgroup m n) :=
  (subgroup m n hn u).comap (ParityLink.subgroup m n).subtype

private instance decidableMemParityComplement (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    DecidablePred (fun g : ParityLink.subgroup m n => g ∈ parityComplement m n hn u) :=
  fun g => inferInstanceAs (Decidable (g.val ∈ subgroup m n hn u))

private theorem diagonal_not_mem (m n : ℕ) (hm : Even m) (hn : Odd n) (u : (ZMod 4)ˣ) :
    ParityLink.diagonal m n ∉ parityComplement m n hn u := by
  intro h
  exact (Nat.not_odd_iff_even.mpr hm) ((diagonal_mem_iff m n hn u).mp h)

private theorem complement_cover (m n : ℕ) (hm : Even m) (hn : Odd n) (u : (ZMod 4)ˣ)
    (g : ParityLink.subgroup m n) :
    g ∈ parityComplement m n hn u ∨ g * ParityLink.diagonal m n ∈ parityComplement m n hn u := by
  have hp : ParityLink.circleParity m g.val.1 = parity n g.val.2 := g.property
  have ha : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (circleCharacter m g.val.1).toAdd = (ParityLink.circleParity m g.val.1).toAdd :=
    DFunLike.congr_fun (ZMod.castHom_comp (by decide : 2 ∣ 4) (dvd_mul_right 4 m)) _
  have hmod : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (circleCharacter m g.val.1).toAdd =
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (character n hn u g.val.2).toAdd := by
    rw [ha, character_reduce_mod_two, hp]
  have hfinite : ∀ a b : ZMod 4,
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) a =
        (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) b → a = b ∨ a = b + 2 := by decide
  have hd : circleCharacter m (ParityLink.diagonal m n).val.1 = 1 := by
    change Multiplicative.ofAdd ((ZMod.castHom (dvd_mul_right 4 m) (ZMod 4))
      (2 * (m : ZMod (4 * m)))) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    rw [map_mul, map_ofNat, map_natCast]
    have hcast : ((2 * m : ℕ) : ZMod 4) = 2 * (m : ZMod 4) := by push_cast; rfl
    rw [← hcast]
    apply (ZMod.natCast_eq_zero_iff (2 * m) 4).mpr
    rcases hm with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  rcases hfinite _ _ hmod with h | h
  · left
    change circleCharacter m g.val.1 = character n hn u g.val.2
    exact Multiplicative.toAdd.injective h
  · right
    change circleCharacter m (g.val.1 * (ParityLink.diagonal m n).val.1) =
      character n hn u (g.val.2 * QuaternionGroup.a n)
    rw [map_mul, map_mul, hd, mul_one, character_half]
    exact Multiplicative.toAdd.injective h

private def rawComplementEquiv (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    subgroup m n hn u ≃* parityComplement m n hn u where
  toFun g := ⟨inclusion m n hn u g, g.property⟩
  invFun g := ⟨g.val.val, g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Retain a representative in the quartic fiber, or multiply it by the shared sign. -/
def evenRepresentative (m n : ℕ) (hm : Even m) (hn : Odd n) (u : (ZMod 4)ˣ)
    (g : ParityLink.subgroup m n) : subgroup m n hn u :=
  if hg : g.val ∈ subgroup m n hn u then ⟨g.val, hg⟩ else
    ⟨(g * ParityLink.diagonal m n).val, (complement_cover m n hm hn u g).resolve_left hg⟩

/-- The correction acts on the original ambient pair. -/
theorem evenRepresentative_val (m n : ℕ) (hm : Even m) (hn : Odd n) (u : (ZMod 4)ˣ)
    (g : ParityLink.subgroup m n) :
    (evenRepresentative m n hm hn u g).val =
      if g.val ∈ subgroup m n hn u then g.val else (g * ParityLink.diagonal m n).val := by
  unfold evenRepresentative
  split_ifs <;> rfl

/-- For every even left parameter, both quartic presentations are computably
isomorphic to the accepted effective parity link. No freeness is required. -/
def evenEquiv (m n : ℕ) (hm : Even m) (hn : Odd n) (u : (ZMod 4)ˣ) :
    Effective m n hn u ≃* ParityLink.Effective m n :=
  (((QuotientGroup.quotientMulEquivOfEq (centralKernel_eq_bot_even m n hm hn u)).trans
    QuotientGroup.quotientBot).trans (rawComplementEquiv m n hn u)).trans
    (Subgroup.CentralComplement.quotientEquiv (parityComplement m n hn u)
      (ParityLink.centralKernel m n) (ParityLink.diagonal m n)
      (diagonal_not_mem m n hm hn u) (fun _ => Iff.rfl)
      (complement_cover m n hm hn u)).symm

/-- The forward map is inclusion of the actual pair followed by the old quotient map. -/
theorem evenEquiv_apply_mk (m n : ℕ) (hm : Even m) (hn : Odd n) (u : (ZMod 4)ˣ)
    (g : subgroup m n hn u) :
    evenEquiv m n hm hn u (QuotientGroup.mk' (centralKernel m n hn u) g) =
      QuotientGroup.mk' (ParityLink.centralKernel m n) (inclusion m n hn u g) := rfl

/-- The inverse is exactly the explicit correction of an old parity representative. -/
theorem evenEquiv_symm_apply_mk (m n : ℕ) (hm : Even m) (hn : Odd n) (u : (ZMod 4)ˣ)
    (g : ParityLink.subgroup m n) :
    (evenEquiv m n hm hn u).symm (QuotientGroup.mk' (ParityLink.centralKernel m n) g) =
      QuotientGroup.mk' (centralKernel m n hn u) (evenRepresentative m n hm hn u g) := by
  apply (evenEquiv m n hm hn u).injective
  rw [MulEquiv.apply_symm_apply, evenEquiv_apply_mk]
  unfold evenRepresentative
  split_ifs with hg
  · rfl
  · change QuotientGroup.mk' (ParityLink.centralKernel m n) g =
      QuotientGroup.mk' (ParityLink.centralKernel m n) (g * ParityLink.diagonal m n)
    have hd : QuotientGroup.mk' (ParityLink.centralKernel m n) (ParityLink.diagonal m n) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
    rw [map_mul, hd, mul_one]

end QuaternionGroup.QuarticLink
