/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.QuarticCharacter
import RicciFlow.GroupTheory.Quaternion.ParityLink

/-! # Both quartic gluings of a cyclic and an odd generalized quaternion group -/

namespace QuaternionGroup.QuarticLink

private def twist (u : (ZMod 4)ˣ) : Multiplicative (ZMod 4) →* Multiplicative (ZMod 4) where
  toFun a := Multiplicative.ofAdd ((u : ZMod 4) * a.toAdd)
  map_one' := congrArg Multiplicative.ofAdd (mul_zero _)
  map_mul' a b := congrArg Multiplicative.ofAdd (mul_add (u : ZMod 4) a.toAdd b.toAdd)

private theorem unit_reduce (u : (ZMod 4)ˣ) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (u : ZMod 4) = 1 := by
  have h : ∀ u : (ZMod 4)ˣ,
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (u : ZMod 4) = 1 := by decide
  exact h u

/-- The quartic character with the selected gluing unit. -/
def character (n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    QuaternionGroup n →* Multiplicative (ZMod 4) := (twist u).comp (quarticCharacter n hn)

theorem character_apply (n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) (g : QuaternionGroup n) :
    character n hn u g = Multiplicative.ofAdd ((u : ZMod 4) *
      (quarticCharacter n hn g).toAdd) := rfl

/-- Reduction of either gluing character is the accepted parity character. -/
theorem character_reduce_mod_two (n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ)
    (g : QuaternionGroup n) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (character n hn u g).toAdd =
      (parity n g).toAdd := by
  rw [character_apply]
  change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
    ((u : ZMod 4) * (quarticCharacter n hn g).toAdd) = _
  rw [map_mul, unit_reduce, one_mul, quarticCharacter_reduce_mod_two]

/-- Both gluing units fix the character of the central sign. -/
theorem character_half (n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    character n hn u (.a n) = Multiplicative.ofAdd 2 := by
  rw [character_apply, quarticCharacter_half]
  apply congrArg Multiplicative.ofAdd
  change (u : ZMod 4) * 2 = 2
  have h : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) * 2 = 2 := by decide
  exact h u

/-- Reduction of the left cyclic factor modulo four. -/
def circleCharacter (m : ℕ) : Multiplicative (ZMod (4 * m)) →* Multiplicative (ZMod 4) :=
  (ZMod.castHom (dvd_mul_right 4 m) (ZMod 4)).toAddMonoidHom.toMultiplicative

private theorem circle_reduce_mod_two (m : ℕ) (t : Multiplicative (ZMod (4 * m))) :
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (circleCharacter m t).toAdd =
      (ParityLink.circleParity m t).toAdd := by
  exact DFunLike.congr_fun (ZMod.castHom_comp (by decide : 2 ∣ 4) (dvd_mul_right 4 m)) t.toAdd

/-- The actual fiber product for either of the two quartic gluings. -/
def subgroup (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    Subgroup (Multiplicative (ZMod (4 * m)) × QuaternionGroup n) :=
  ((circleCharacter m).comp (MonoidHom.fst _ _)).eqLocus
    ((character n hn u).comp (MonoidHom.snd _ _))

instance decidableMem (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    DecidablePred (fun g : Multiplicative (ZMod (4 * m)) × QuaternionGroup n =>
      g ∈ subgroup m n hn u) :=
  fun g => inferInstanceAs (Decidable (circleCharacter m g.1 = character n hn u g.2))

theorem subgroup_le_parity (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    subgroup m n hn u ≤ ParityLink.subgroup m n := by
  intro g hg
  change circleCharacter m g.1 = character n hn u g.2 at hg
  change ParityLink.circleParity m g.1 = parity n g.2
  apply Multiplicative.toAdd.injective
  have h := congrArg (fun z : Multiplicative (ZMod 4) =>
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) z.toAdd) hg
  rw [circle_reduce_mod_two, character_reduce_mod_two] at h
  exact h

/-- The actual inclusion into the accepted parity fiber. -/
def inclusion (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    subgroup m n hn u →* ParityLink.subgroup m n :=
  Subgroup.inclusion (subgroup_le_parity m n hn u)

/-- The canonical diagonal intersection, including the odd-parameter branch. -/
def centralKernel (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    Subgroup (subgroup m n hn u) :=
  (ParityLink.centralKernel m n).comap (inclusion m n hn u)

theorem mem_centralKernel_iff (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ)
    (g : subgroup m n hn u) :
    g ∈ centralKernel m n hn u ↔
      g.val = 1 ∨ g.val = (Multiplicative.ofAdd (2 * (m : ZMod (4 * m))), QuaternionGroup.a n) := by
  change inclusion m n hn u g = 1 ∨ inclusion m n hn u g = ParityLink.diagonal m n ↔ _
  exact or_congr Subtype.ext_iff Subtype.ext_iff

instance decidableMemCentralKernel (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    DecidablePred (fun g : subgroup m n hn u => g ∈ centralKernel m n hn u) :=
  fun g => inferInstanceAs (Decidable (inclusion m n hn u g ∈ ParityLink.centralKernel m n))

instance centralKernel_normal (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    (centralKernel m n hn u).Normal := inferInstanceAs
      ((ParityLink.centralKernel m n).comap (inclusion m n hn u)).Normal

instance (priority := 2000) decidableRelCentralKernel (m n : ℕ) (hn : Odd n)
    (u : (ZMod 4)ˣ) : DecidableRel (QuotientGroup.leftRel (centralKernel m n hn u)).r :=
  fun a b => decidable_of_iff (a⁻¹ * b ∈ centralKernel m n hn u)
    QuotientGroup.leftRel_apply.symm

/-- The standard quotient by the actual intersection with the central diagonal. -/
abbrev Effective (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :=
  subgroup m n hn u ⧸ centralKernel m n hn u

instance (priority := 2000) decidableEqEffective (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ) :
    DecidableEq (Effective m n hn u) :=
  @Quotient.decidableEq _ (QuotientGroup.leftRel (centralKernel m n hn u))
    (decidableRelCentralKernel m n hn u)

/-- Every odd left residue admits an off-circle partner in either quartic gluing. -/
theorem exists_off_mem (m n : ℕ) (hn : Odd n) (u : (ZMod 4)ˣ)
    (t : Multiplicative (ZMod (4 * m)))
    (ht : ParityLink.circleParity m t = Multiplicative.ofAdd 1) :
    ∃ j : ZMod (2 * n), (t, QuaternionGroup.xa j) ∈ subgroup m n hn u := by
  let r : ZMod 4 := (↑u⁻¹ : ZMod 4) * (circleCharacter m t).toAdd
  have hr : (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) r = 1 := by
    dsimp only [r]
    rw [map_mul, unit_reduce, one_mul, circle_reduce_mod_two, ht]
    rfl
  obtain ⟨j, hj⟩ := quarticCharacter_xa_surjective_odd n hn r hr
  refine ⟨j, ?_⟩
  change circleCharacter m t = character n hn u (QuaternionGroup.xa j)
  rw [character_apply, hj]
  apply Multiplicative.toAdd.injective
  change (circleCharacter m t).toAdd = (u : ZMod 4) * r
  dsimp only [r]
  have hu : (u : ZMod 4) * (↑u⁻¹ : ZMod 4) = 1 := by simp
  rw [← mul_assoc, hu, one_mul]

end QuaternionGroup.QuarticLink
