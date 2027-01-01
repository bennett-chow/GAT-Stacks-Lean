/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.TetrahedralSubdirect
import RicciFlow.GroupTheory.Quotient.CentralCyclic

/-! # Tetrahedral subdirect products at every positive cyclic order

The fibers use canonical residue reduction in the unchanged left coordinates.
Odd-order presentations pull back through the explicit central quotient map;
the pullback is again subdirect and maps onto the original subgroup.
-/

namespace BinaryTetrahedral.CyclicSubdirect

open CentralCyclicQuotient

local instance : Inv (Group →* Multiplicative (ZMod 3)) := MonoidHom.instInv

/-- The normalized cubic fiber at an arbitrary left order divisible by three. -/
def cubicFiber (n : ℕ) (hd : 3 ∣ n) : Subgroup (Multiplicative (ZMod n) × Group) :=
  (((ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative).comp
    (MonoidHom.fst _ _)).eqLocus (cubicCharacter.comp (MonoidHom.snd _ _))

/-- The inverse-character cubic fiber in the same ambient coordinates. -/
def inverseCubicFiber (n : ℕ) (hd : 3 ∣ n) : Subgroup (Multiplicative (ZMod n) × Group) :=
  (((ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative).comp
    (MonoidHom.fst _ _)).eqLocus ((cubicCharacter⁻¹).comp (MonoidHom.snd _ _))

instance decidableMemCubicFiber (n : ℕ) (hd : 3 ∣ n) :
    DecidablePred (fun g => g ∈ cubicFiber n hd) :=
  fun g => inferInstanceAs (Decidable
    ((ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative g.1 = cubicCharacter g.2))

instance decidableMemInverseCubicFiber (n : ℕ) (hd : 3 ∣ n) :
    DecidablePred (fun g => g ∈ inverseCubicFiber n hd) :=
  fun g => inferInstanceAs (Decidable
    ((ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative g.1 = (cubicCharacter g.2)⁻¹))

/-- At left order `6m` this is the accepted normalized subgroup. -/
theorem cubicFiber_six_mul (m : ℕ) (hd : 3 ∣ 6 * m) :
    cubicFiber (6 * m) hd = CubicLink.subgroup m := rfl

/-- At left order `6m` this is the accepted inverse-character subgroup. -/
theorem inverseCubicFiber_six_mul (m : ℕ) (hd : 3 ∣ 6 * m) :
    inverseCubicFiber (6 * m) hd = CubicInverseLink.subgroup m := rfl

/-- The normalized fiber has onto left projection at every admissible order. -/
theorem cubicFiber_fst_surjective (n : ℕ) (hd : 3 ∣ n) :
    Function.Surjective (Prod.fst ∘ (cubicFiber n hd).subtype) := by
  intro t
  obtain ⟨g, hg⟩ := cubicCharacter_surjective
    ((ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative t)
  exact ⟨⟨(t, g), hg.symm⟩, rfl⟩

/-- The normalized fiber has onto right projection at every admissible order. -/
theorem cubicFiber_snd_surjective (n : ℕ) (hd : 3 ∣ n) :
    Function.Surjective (Prod.snd ∘ (cubicFiber n hd).subtype) := by
  intro g
  obtain ⟨r, hr⟩ := ZMod.castHom_surjective hd (cubicCharacter g).toAdd
  exact ⟨⟨(Multiplicative.ofAdd r, g), congrArg Multiplicative.ofAdd hr⟩, rfl⟩

/-- The inverse fiber also has onto left projection. -/
theorem inverseCubicFiber_fst_surjective (n : ℕ) (hd : 3 ∣ n) :
    Function.Surjective (Prod.fst ∘ (inverseCubicFiber n hd).subtype) := by
  intro t
  obtain ⟨g, hg⟩ := cubicCharacter_surjective
    ((ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative t)⁻¹
  refine ⟨⟨(t, g), ?_⟩, rfl⟩
  change (ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative t = (cubicCharacter g)⁻¹
  rw [hg]
  exact (inv_inv _).symm

/-- The inverse fiber also has onto right projection. -/
theorem inverseCubicFiber_snd_surjective (n : ℕ) (hd : 3 ∣ n) :
    Function.Surjective (Prod.snd ∘ (inverseCubicFiber n hd).subtype) := by
  intro g
  obtain ⟨r, hr⟩ := ZMod.castHom_surjective hd ((cubicCharacter g)⁻¹).toAdd
  exact ⟨⟨(Multiplicative.ofAdd r, g), congrArg Multiplicative.ofAdd hr⟩, rfl⟩

/-- The normalized cubic fiber is proper. -/
theorem cubicFiber_ne_top (n : ℕ) (hd : 3 ∣ n) : cubicFiber n hd ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (Multiplicative.ofAdd 1)
  have hm : (1, g) ∈ cubicFiber n hd := by rw [h]; trivial
  change (ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative 1 = cubicCharacter g at hm
  rw [map_one, hg] at hm
  exact (by decide : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1) hm

/-- The inverse cubic fiber is proper. -/
theorem inverseCubicFiber_ne_top (n : ℕ) (hd : 3 ∣ n) : inverseCubicFiber n hd ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (Multiplicative.ofAdd 1)
  have hm : (1, g) ∈ inverseCubicFiber n hd := by rw [h]; trivial
  change (ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative 1 =
    (cubicCharacter g)⁻¹ at hm
  rw [map_one, hg] at hm
  exact (by decide : (1 : Multiplicative (ZMod 3)) ≠ (Multiplicative.ofAdd 1)⁻¹) hm

/-- The two canonical fibers are distinct without changing ambient coordinates. -/
theorem cubicFiber_ne_inverse (n : ℕ) (hd : 3 ∣ n) : cubicFiber n hd ≠ inverseCubicFiber n hd := by
  intro h
  obtain ⟨g, hg⟩ := cubicCharacter_surjective (Multiplicative.ofAdd 1)
  have ht : (ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative
      (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 :=
    congrArg Multiplicative.ofAdd (map_one (ZMod.castHom hd (ZMod 3)))
  have hm : (Multiplicative.ofAdd 1, g) ∈ cubicFiber n hd := ht.trans hg.symm
  rw [h] at hm
  change (ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative
    (Multiplicative.ofAdd 1) = (cubicCharacter g)⁻¹ at hm
  rw [ht, hg] at hm
  exact (by decide : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) ≠
    (Multiplicative.ofAdd 1)⁻¹) hm

/-- The actual subdirect subgroup is full or one of the two canonical cubic fibers. -/
theorem subdirect_eq_top_or_fiber (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n) × Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) :
    H = ⊤ ∨ ∃ hd : 3 ∣ n, H = cubicFiber n hd ∨ H = inverseCubicFiber n hd := by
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
    right
    refine ⟨hd, ?_⟩
    rcases surjective_cubicCharacter_eq χ hχ with hχeq | hχeq
    · left
      ext ⟨t, g⟩
      rw [hmem, hχeq]
      rfl
    · right
      ext ⟨t, g⟩
      rw [hmem, hχeq]
      rfl

/-- A proper subdirect product forces divisibility of the actual left order by three. -/
theorem three_dvd_of_proper (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n) × Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤) : 3 ∣ n := by
  rcases subdirect_eq_top_or_fiber n H hleft hright with h | ⟨hd, _⟩
  · exact (hproper h).elim
  · exact hd

/-- If three does not divide the left order, every subdirect product is the full product. -/
theorem subdirect_eq_top_of_not_three_dvd (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n) × Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hn : ¬3 ∣ n) : H = ⊤ := by
  by_contra h
  exact hn (three_dvd_of_proper n H hleft hright h)

/-- The actual right central sign belongs to every subdirect product. -/
theorem centralSign_mem_of_subdirect (n : ℕ) [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n) × Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) : (1, centralSign) ∈ H := by
  have hs : cubicCharacter centralSign = 1 := by decide +kernel
  rcases subdirect_eq_top_or_fiber n H hleft hright with h | ⟨hd, h | h⟩
  · rw [h]
    trivial
  · rw [h]
    change (ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative 1 = cubicCharacter centralSign
    rw [map_one, hs]
  · rw [h]
    change (ZMod.castHom hd (ZMod 3)).toAddMonoidHom.toMultiplicative 1 =
      (cubicCharacter centralSign)⁻¹
    rw [map_one, hs]
    exact inv_one.symm

/-- Pull back an odd-order presentation along the explicit shared-sign quotient map. -/
def oddPullback (n : ℕ) (hn : Odd n) (H : Subgroup (Multiplicative (ZMod n) × Group)) :
    Subgroup (Multiplicative (ZMod (2 * n)) × Group) :=
  H.comap (centralMap n hn centralSign centralSign_sq centralSign_commute)

/-- Restrict the central quotient map to the actual pullback subgroup. -/
def oddPullbackMap (n : ℕ) (hn : Odd n) (H : Subgroup (Multiplicative (ZMod n) × Group)) :
    oddPullback n hn H →* H where
  toFun g := ⟨centralMap n hn centralSign centralSign_sq centralSign_commute g.val, g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

/-- The restricted map keeps its specified ambient-coordinate formula. -/
theorem oddPullbackMap_apply_val (n : ℕ) (hn : Odd n)
    (H : Subgroup (Multiplicative (ZMod n) × Group)) (g : oddPullback n hn H) :
    (oddPullbackMap n hn H g).val =
      centralMap n hn centralSign centralSign_sq centralSign_commute g.val := rfl

/-- The explicit doubled-coordinate section lands in the pullback. -/
def oddPullbackSection (n : ℕ) (hn : Odd n)
    (H : Subgroup (Multiplicative (ZMod n) × Group)) (g : H) : oddPullback n hn H :=
  ⟨sectionMap n g.val, by
    let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
    change centralMap n hn centralSign centralSign_sq centralSign_commute (sectionMap n g.val) ∈ H
    rw [section_rightInverse n hn centralSign centralSign_sq centralSign_commute]
    exact g.property⟩

/-- The doubled-coordinate section is a right inverse of the restricted quotient map. -/
theorem oddPullbackMap_section (n : ℕ) (hn : Odd n)
    (H : Subgroup (Multiplicative (ZMod n) × Group)) (g : H) :
    oddPullbackMap n hn H (oddPullbackSection n hn H g) = g := by
  let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  exact Subtype.ext (section_rightInverse n hn centralSign centralSign_sq centralSign_commute g.val)

/-- The restricted central quotient map is onto the actual original subgroup. -/
theorem oddPullbackMap_surjective (n : ℕ) (hn : Odd n)
    (H : Subgroup (Multiplicative (ZMod n) × Group)) :
    Function.Surjective (oddPullbackMap n hn H) :=
  fun g => ⟨oddPullbackSection n hn H g, oddPullbackMap_section n hn H g⟩

/-- Onto left projection is preserved by the odd central pullback. -/
theorem oddPullback_fst_surjective (n : ℕ) (hn : Odd n)
    (H : Subgroup (Multiplicative (ZMod n) × Group))
    (hleft : Function.Surjective (Prod.fst ∘ H.subtype)) :
    Function.Surjective (Prod.fst ∘ (oddPullback n hn H).subtype) := by
  intro t
  obtain ⟨g, hg⟩ := hleft (Multiplicative.ofAdd (ZMod.OddDouble.halfResidue n hn t.toAdd))
  change g.val.1 = Multiplicative.ofAdd (ZMod.OddDouble.halfResidue n hn t.toAdd) at hg
  let s := centralSign ^ (ZMod.OddDouble.parity n t.toAdd).val
  refine ⟨⟨(t, s⁻¹ * g.val.2), ?_⟩, rfl⟩
  change (Multiplicative.ofAdd (ZMod.OddDouble.halfResidue n hn t.toAdd),
    s * (s⁻¹ * g.val.2)) ∈ H
  rw [mul_inv_cancel_left, ← hg]
  exact g.property

/-- Onto right projection is preserved by the same explicit section. -/
theorem oddPullback_snd_surjective (n : ℕ) (hn : Odd n)
    (H : Subgroup (Multiplicative (ZMod n) × Group))
    (hright : Function.Surjective (Prod.snd ∘ H.subtype)) :
    Function.Surjective (Prod.snd ∘ (oddPullback n hn H).subtype) := by
  intro q
  obtain ⟨g, hg⟩ := hright q
  exact ⟨oddPullbackSection n hn H g, hg⟩

/-- The odd central pullback is full exactly when the original subgroup is full. -/
theorem oddPullback_eq_top_iff (n : ℕ) (hn : Odd n)
    (H : Subgroup (Multiplicative (ZMod n) × Group)) : oddPullback n hn H = ⊤ ↔ H = ⊤ := by
  let : NeZero n := ⟨by obtain ⟨k, hk⟩ := hn; omega⟩
  constructor
  · intro hp
    apply (Subgroup.eq_top_iff' H).mpr
    intro g
    have hg : sectionMap n g ∈ oddPullback n hn H := by rw [hp]; trivial
    change centralMap n hn centralSign centralSign_sq centralSign_commute (sectionMap n g) ∈ H at hg
    rw [section_rightInverse n hn centralSign centralSign_sq centralSign_commute] at hg
    exact hg
  · rintro rfl
    exact Subgroup.comap_top _

private theorem cubic_halfResidue (n : ℕ) (hn : Odd n) (hd : 3 ∣ n)
    (t : ZMod (2 * n)) :
    ZMod.castHom hd (ZMod 3) (ZMod.OddDouble.halfResidue n hn t) =
      -ZMod.castHom (dvd_mul_of_dvd_right hd 2) (ZMod 3) t := by
  have h := congrArg (ZMod.castHom hd (ZMod 3)) (ZMod.OddDouble.two_mul_half n hn t)
  rw [map_mul, map_ofNat] at h
  change 2 * ZMod.castHom hd (ZMod 3) (ZMod.OddDouble.halfResidue n hn t) =
    ((ZMod.castHom hd (ZMod 3)).comp
      (ZMod.castHom (dvd_mul_left n 2) (ZMod n))) t at h
  rw [ZMod.castHom_comp] at h
  have htwo : (2 : ZMod 3) = -1 := by decide +kernel
  rw [htwo] at h
  have hneg : -ZMod.castHom hd (ZMod 3) (ZMod.OddDouble.halfResidue n hn t) =
      ZMod.castHom (dvd_mul_of_dvd_right hd 2) (ZMod 3) t :=
    (neg_one_mul _).symm.trans h
  exact neg_eq_iff_eq_neg.mp hneg

/-- Halving an odd cyclic coordinate interchanges the two cubic gluing labels. -/
theorem oddPullback_cubicFiber_eq_inverse (n : ℕ) (hn : Odd n) (hd : 3 ∣ n) :
    oddPullback n hn (cubicFiber n hd) =
      inverseCubicFiber (2 * n) (dvd_mul_of_dvd_right hd 2) := by
  ext g
  change Multiplicative.ofAdd
      (ZMod.castHom hd (ZMod 3) (ZMod.OddDouble.halfResidue n hn g.1.toAdd)) =
    cubicCharacter (centralSign ^ (ZMod.OddDouble.parity n g.1.toAdd).val * g.2) ↔
    Multiplicative.ofAdd (ZMod.castHom (dvd_mul_of_dvd_right hd 2) (ZMod 3) g.1.toAdd) =
      (cubicCharacter g.2)⁻¹
  have hs : cubicCharacter centralSign = 1 := by decide +kernel
  rw [cubic_halfResidue, map_mul, map_pow, hs, one_pow, one_mul]
  exact inv_eq_iff_eq_inv

/-- The inverse cubic fiber pulls back to the normalized fiber in unchanged ambient coordinates. -/
theorem oddPullback_inverseCubicFiber_eq_cubic (n : ℕ) (hn : Odd n) (hd : 3 ∣ n) :
    oddPullback n hn (inverseCubicFiber n hd) =
      cubicFiber (2 * n) (dvd_mul_of_dvd_right hd 2) := by
  ext g
  change Multiplicative.ofAdd
      (ZMod.castHom hd (ZMod 3) (ZMod.OddDouble.halfResidue n hn g.1.toAdd)) =
    (cubicCharacter (centralSign ^ (ZMod.OddDouble.parity n g.1.toAdd).val * g.2))⁻¹ ↔
    Multiplicative.ofAdd (ZMod.castHom (dvd_mul_of_dvd_right hd 2) (ZMod 3) g.1.toAdd) =
      cubicCharacter g.2
  have hs : cubicCharacter centralSign = 1 := by decide +kernel
  rw [cubic_halfResidue, map_mul, map_pow, hs, one_pow, one_mul]
  exact inv_inj

end BinaryTetrahedral.CyclicSubdirect
