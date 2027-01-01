/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralAbelianization
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedralAbelianization
import RicciFlow.GroupTheory.Quaternion.BinaryIcosahedralPerfect
import RicciFlow.NumberTheory.ZMod.Characters
import Mathlib.Algebra.Group.Hom.Instances

/-! # Cyclic character exhaustion for the actual binary polyhedral models

The target modulus is arbitrary, including zero. Non-surjective characters are
covered by the universal factorization theorems; the lists here classify onto maps.
-/

namespace BinaryTetrahedral

local instance : Inv (Group →* Multiplicative (ZMod 3)) := MonoidHom.instInv

/-- The only cyclic quotient orders are one and three. -/
theorem surjective_cyclicCharacter_order {d : ℕ}
    (f : Group →* Multiplicative (ZMod d)) (hf : Function.Surjective f) :
    d = 1 ∨ d = 3 := by
  obtain ⟨ψ, hψ, _⟩ := existsUnique_character_factor f
  have hs : Function.Surjective ψ := by
    intro y
    obtain ⟨g, hg⟩ := hf y
    exact ⟨cubicCharacter g, (DFunLike.congr_fun hψ g).trans hg⟩
  have hd := ZMod.dvd_of_surjective_characterHom ψ hs
  have hb := Nat.le_of_dvd (by decide : 0 < 3) hd
  interval_cases d <;> norm_num at *

/-- Both listed quotient orders occur, and no other cyclic target is onto. -/
theorem exists_surjective_cyclicCharacter_iff (d : ℕ) :
    (∃ f : Group →* Multiplicative (ZMod d), Function.Surjective f) ↔ d = 1 ∨ d = 3 := by
  constructor
  · rintro ⟨f, hf⟩
    exact surjective_cyclicCharacter_order f hf
  · rintro (rfl | rfl)
    · exact ⟨1, fun y => ⟨1, Subsingleton.elim _ y⟩⟩
    · exact ⟨cubicCharacter, cubicCharacter_surjective⟩

/-- Every onto cubic character is the accepted character or its inverse. -/
theorem surjective_cubicCharacter_eq (f : Group →* Multiplicative (ZMod 3))
    (hf : Function.Surjective f) : f = cubicCharacter ∨ f = cubicCharacter⁻¹ := by
  obtain ⟨ψ, hψ, _⟩ := existsUnique_character_factor f
  have hs : Function.Surjective ψ := by
    intro y
    obtain ⟨g, hg⟩ := hf y
    exact ⟨cubicCharacter g, (DFunLike.congr_fun hψ g).trans hg⟩
  obtain ⟨u, hu⟩ := ZMod.characterHom_isUnit_of_surjective ψ hs
  have hu' : u = 1 ∨ u = -1 := by
    have hall : ∀ v : (ZMod 3)ˣ, v = 1 ∨ v = -1 := by decide
    exact hall u
  rcases hu' with rfl | rfl
  · left
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    have he : ψ (cubicCharacter g) = f g := DFunLike.congr_fun hψ g
    calc
      (f g).toAdd = (ψ (cubicCharacter g)).toAdd := congrArg Multiplicative.toAdd he.symm
      _ = (ψ (Multiplicative.ofAdd 1)).toAdd * (cubicCharacter g).toAdd :=
        ZMod.characterHom_apply_eq_mul ψ (cubicCharacter g)
      _ = _ := (congrArg (fun z : ZMod 3 => z * (cubicCharacter g).toAdd)
        hu.symm).trans (by simp)
  · right
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    change (f g).toAdd = -(cubicCharacter g).toAdd
    have he : ψ (cubicCharacter g) = f g := DFunLike.congr_fun hψ g
    calc
      (f g).toAdd = (ψ (cubicCharacter g)).toAdd := congrArg Multiplicative.toAdd he.symm
      _ = (ψ (Multiplicative.ofAdd 1)).toAdd * (cubicCharacter g).toAdd :=
        ZMod.characterHom_apply_eq_mul ψ (cubicCharacter g)
      _ = _ := (congrArg (fun z : ZMod 3 => z * (cubicCharacter g).toAdd)
        hu.symm).trans (by simp; rfl)

end BinaryTetrahedral

namespace BinaryOctahedral

/-- The only cyclic quotient orders are one and two. -/
theorem surjective_cyclicCharacter_order {d : ℕ}
    (f : Group →* Multiplicative (ZMod d)) (hf : Function.Surjective f) :
    d = 1 ∨ d = 2 := by
  obtain ⟨ψ, hψ, _⟩ := existsUnique_character_factor f
  have hs : Function.Surjective ψ := by
    intro y
    obtain ⟨g, hg⟩ := hf y
    exact ⟨parity g, (DFunLike.congr_fun hψ g).trans hg⟩
  have hd := ZMod.dvd_of_surjective_characterHom ψ hs
  have hb := Nat.le_of_dvd (by decide : 0 < 2) hd
  interval_cases d <;> norm_num at *

/-- Both listed quotient orders occur, including the trivial quotient. -/
theorem exists_surjective_cyclicCharacter_iff (d : ℕ) :
    (∃ f : Group →* Multiplicative (ZMod d), Function.Surjective f) ↔ d = 1 ∨ d = 2 := by
  constructor
  · rintro ⟨f, hf⟩
    exact surjective_cyclicCharacter_order f hf
  · rintro (rfl | rfl)
    · exact ⟨1, fun y => ⟨1, Subsingleton.elim _ y⟩⟩
    · exact ⟨parity, parity_surjective⟩

/-- Every onto binary character is the accepted parity character. -/
theorem surjective_binaryCharacter_eq (f : Group →* Multiplicative (ZMod 2))
    (hf : Function.Surjective f) : f = parity := by
  obtain ⟨ψ, hψ, _⟩ := existsUnique_character_factor f
  have hs : Function.Surjective ψ := by
    intro y
    obtain ⟨g, hg⟩ := hf y
    exact ⟨parity g, (DFunLike.congr_fun hψ g).trans hg⟩
  obtain ⟨u, hu⟩ := ZMod.characterHom_isUnit_of_surjective ψ hs
  have hu' : u = 1 := Subsingleton.elim _ _
  subst u
  apply MonoidHom.ext
  intro g
  apply Multiplicative.toAdd.injective
  have he : ψ (parity g) = f g := DFunLike.congr_fun hψ g
  calc
    (f g).toAdd = (ψ (parity g)).toAdd := congrArg Multiplicative.toAdd he.symm
    _ = (ψ (Multiplicative.ofAdd 1)).toAdd * (parity g).toAdd :=
      ZMod.characterHom_apply_eq_mul ψ (parity g)
    _ = _ := (congrArg (fun z : ZMod 2 => z * (parity g).toAdd) hu.symm).trans (by simp)

end BinaryOctahedral

namespace BinaryIcosahedral

/-- No nontrivial cyclic quotient of the actual icosahedral model exists. -/
theorem surjective_cyclicCharacter_order {d : ℕ}
    (f : Group →* Multiplicative (ZMod d)) (hf : Function.Surjective f) : d = 1 := by
  have hs : Function.Surjective (1 : Multiplicative (ZMod 1) →* Multiplicative (ZMod d)) := by
    intro y
    obtain ⟨g, hg⟩ := hf y
    refine ⟨1, ?_⟩
    simpa only [character_eq_one f, MonoidHom.one_apply] using hg
  exact Nat.dvd_one.mp (ZMod.dvd_of_surjective_characterHom _ hs)

/-- The trivial cyclic quotient is the entire list. -/
theorem exists_surjective_cyclicCharacter_iff (d : ℕ) :
    (∃ f : Group →* Multiplicative (ZMod d), Function.Surjective f) ↔ d = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    exact surjective_cyclicCharacter_order f hf
  · rintro rfl
    exact ⟨1, fun y => ⟨1, Subsingleton.elim _ y⟩⟩

end BinaryIcosahedral
