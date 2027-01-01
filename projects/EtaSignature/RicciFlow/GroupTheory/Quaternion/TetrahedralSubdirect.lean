/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Subgroup.CyclicSubdirect
import RicciFlow.GroupTheory.Quaternion.PolyhedralCharacterExhaustion
import RicciFlow.GroupTheory.Quaternion.CubicInverseLink

/-! # Actual cyclic-left tetrahedral subdirect subgroups

Every subdirect subgroup of the fixed `C(6m) × T*` model equals the full product,
the accepted cubic fiber, or its accepted inverse-character fiber. No change of
the left cyclic coordinate is made in these subgroup equalities.
-/

namespace BinaryTetrahedral

/-- The three actual ambient subgroups exhaust all subdirect products. -/
theorem subdirect_eq_top_or_cubic_or_inverse (m : ℕ) [NeZero m]
    (H : Subgroup (Multiplicative (ZMod (6 * m)) × Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) :
    H = ⊤ ∨ H = CubicLink.subgroup m ∨ H = CubicInverseLink.subgroup m := by
  obtain ⟨d, hd, χ, _, hχ, hmem⟩ := H.exists_cyclic_fiber_of_surjective hleft hright
  rcases surjective_cyclicCharacter_order χ hχ with h | h
  · subst d
    left
    apply (Subgroup.eq_top_iff' H).mpr
    rintro ⟨t, g⟩
    apply (hmem t g).mpr
    apply Multiplicative.toAdd.injective
    exact Subsingleton.elim _ _
  · subst d
    rcases surjective_cubicCharacter_eq χ hχ with hχeq | hχeq
    · right
      left
      ext ⟨t, g⟩
      rw [hmem, hχeq]
      rfl
    · right
      right
      ext ⟨t, g⟩
      rw [hmem, hχeq]
      rfl


/-- The cubic fiber projects onto the specified left cyclic group. -/
theorem CubicLink.fst_surjective (m : ℕ) :
    Function.Surjective (Prod.fst ∘ (CubicLink.subgroup m).subtype) := by
  intro t
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (CubicLink.circleCharacter m t)
  exact ⟨⟨(t, g), hg.symm⟩, rfl⟩

/-- The cubic fiber projects onto the actual tetrahedral group. -/
theorem CubicLink.snd_surjective (m : ℕ) :
    Function.Surjective (Prod.snd ∘ (CubicLink.subgroup m).subtype) := by
  intro g
  obtain ⟨r, hr⟩ := ZMod.castHom_surjective (show 3 ∣ 6 * m by omega) (cubicCharacter g).toAdd
  exact ⟨⟨(Multiplicative.ofAdd r, g), congrArg Multiplicative.ofAdd hr⟩, rfl⟩

/-- The inverse-character fiber also projects onto the specified left cyclic group. -/
theorem CubicInverseLink.fst_surjective (m : ℕ) :
    Function.Surjective (Prod.fst ∘ (CubicInverseLink.subgroup m).subtype) := by
  intro t
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (CubicLink.circleCharacter m t)⁻¹
  refine ⟨⟨(t, g), ?_⟩, rfl⟩
  change CubicLink.circleCharacter m t = (cubicCharacter g)⁻¹
  rw [hg]
  exact (inv_inv _).symm

/-- The inverse-character fiber also projects onto the actual tetrahedral group. -/
theorem CubicInverseLink.snd_surjective (m : ℕ) :
    Function.Surjective (Prod.snd ∘ (CubicInverseLink.subgroup m).subtype) := by
  intro g
  obtain ⟨r, hr⟩ := ZMod.castHom_surjective (show 3 ∣ 6 * m by omega)
    ((cubicCharacter g)⁻¹).toAdd
  exact ⟨⟨(Multiplicative.ofAdd r, g), congrArg Multiplicative.ofAdd hr⟩, rfl⟩

/-- The cubic fiber is a proper ambient subgroup for every parameter. -/
theorem CubicLink.subgroup_ne_top (m : ℕ) : CubicLink.subgroup m ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (Multiplicative.ofAdd 1)
  have hm : (1, g) ∈ CubicLink.subgroup m := by rw [h]; trivial
  change CubicLink.circleCharacter m 1 = cubicCharacter g at hm
  rw [map_one, hg] at hm
  exact (by decide : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1) hm

/-- The inverse-character fiber is a proper ambient subgroup for every parameter. -/
theorem CubicInverseLink.subgroup_ne_top (m : ℕ) : CubicInverseLink.subgroup m ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (Multiplicative.ofAdd 1)
  have hm : (1, g) ∈ CubicInverseLink.subgroup m := by rw [h]; trivial
  change CubicLink.circleCharacter m 1 = (cubicCharacter g)⁻¹ at hm
  rw [map_one, hg] at hm
  exact (by decide : (1 : Multiplicative (ZMod 3)) ≠ (Multiplicative.ofAdd 1)⁻¹) hm

/-- The two character fibers are distinct in the original ambient coordinates. -/
theorem cubic_subgroup_ne_inverse (m : ℕ) :
    CubicLink.subgroup m ≠ CubicInverseLink.subgroup m := by
  intro h
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (Multiplicative.ofAdd 1)
  have ht : CubicLink.circleCharacter m (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 :=
    congrArg Multiplicative.ofAdd (map_one (ZMod.castHom (show 3 ∣ 6 * m by omega) (ZMod 3)))
  have hm : (Multiplicative.ofAdd 1, g) ∈ CubicLink.subgroup m := ht.trans hg.symm
  rw [h] at hm
  change CubicLink.circleCharacter m (Multiplicative.ofAdd 1) = (cubicCharacter g)⁻¹ at hm
  rw [ht, hg] at hm
  exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) ≠
    (Multiplicative.ofAdd 1)⁻¹) hm

end BinaryTetrahedral
