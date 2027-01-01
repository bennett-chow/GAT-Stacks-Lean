/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # CochainPairGluing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CochainPairGluing
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
abbrev Complex := CochainComplex (ModuleCat.{u} ℤ) ℕ

/-- The cohomology class represented by the two actual binary inclusions. -/
def pairClass (P Q : Complex.{u}) (n : ℕ) (a : P.homology n) (b : Q.homology n) :
    (P ⊞ Q).homology n :=
  homologyMap (biprod.inl : P ⟶ P ⊞ Q) n a +
    homologyMap (biprod.inr : Q ⟶ P ⊞ Q) n b

theorem pairClass_fst (P Q : Complex.{u}) (n : ℕ) (a : P.homology n) (b : Q.homology n) :
    homologyMap (biprod.fst : P ⊞ Q ⟶ P) n (pairClass P Q n a b) = a := by
  dsimp only [pairClass]
  rw [map_add]
  change (homologyMap (biprod.inl : P ⟶ P ⊞ Q) n ≫ homologyMap biprod.fst n) a +
    (homologyMap (biprod.inr : Q ⟶ P ⊞ Q) n ≫ homologyMap biprod.fst n) b = a
  rw [← homologyMap_comp, ← homologyMap_comp, biprod.inl_fst, biprod.inr_fst,
    homologyMap_id, homologyMap_zero]
  simp

theorem pairClass_snd (P Q : Complex.{u}) (n : ℕ) (a : P.homology n) (b : Q.homology n) :
    homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n (pairClass P Q n a b) = b := by
  dsimp only [pairClass]
  rw [map_add]
  change (homologyMap (biprod.inl : P ⟶ P ⊞ Q) n ≫ homologyMap biprod.snd n) a +
    (homologyMap (biprod.inr : Q ⟶ P ⊞ Q) n ≫ homologyMap biprod.snd n) b = b
  rw [← homologyMap_comp, ← homologyMap_comp, biprod.inl_snd, biprod.inr_snd,
    homologyMap_id, homologyMap_zero]
  simp

theorem pairClass_difference {P Q T : Complex.{u}} (l : P ⟶ T) (r : Q ⟶ T)
    (n : ℕ) (a : P.homology n) (b : Q.homology n) :
    homologyMap (biprod.desc l (-r)) n (pairClass P Q n a b) =
      homologyMap l n a - homologyMap r n b := by
  dsimp only [pairClass]
  rw [map_add]
  change (homologyMap (biprod.inl : P ⟶ P ⊞ Q) n ≫ homologyMap (biprod.desc l (-r)) n) a +
    (homologyMap (biprod.inr : Q ⟶ P ⊞ Q) n ≫ homologyMap (biprod.desc l (-r)) n) b = _
  rw [← homologyMap_comp, ← homologyMap_comp, biprod.inl_desc, biprod.inr_desc, homologyMap_neg]
  simp [sub_eq_add_neg]

/-- Actual exact cochain sequences glue compatible classes, when their first
and middle/overlap comparisons are genuine quasi-isomorphisms/isomorphisms.
All restriction identities are explicit premises, not assumed class gluing. -/
theorem glue (S : ShortComplex Complex.{u}) (hS : S.ShortExact)
    {G P Q T : Complex.{u}} (c : G ⟶ S.X₁) [QuasiIso c]
    (m : S.X₂ ≅ P ⊞ Q) (t : S.X₃ ≅ T)
    (p : G ⟶ P) (q : G ⟶ Q) (l : P ⟶ T) (r : Q ⟶ T)
    (hp : c ≫ S.f ≫ m.hom ≫ biprod.fst = p)
    (hq : c ≫ S.f ≫ m.hom ≫ biprod.snd = q)
    (hd : S.g ≫ t.hom = m.hom ≫ biprod.desc l (-r))
    (n : ℕ) (a : P.homology n) (b : Q.homology n)
    (hab : homologyMap l n a = homologyMap r n b) :
    ∃ x : G.homology n, homologyMap p n x = a ∧ homologyMap q n x = b := by
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (homologyMap m.hom n)).1
    inferInstance (pairClass P Q n a b)
  have hz : homologyMap S.g n y = 0 := by
    apply (ModuleCat.mono_iff_injective (homologyMap t.hom n)).1 inferInstance
    rw [map_zero]
    change (homologyMap S.g n ≫ homologyMap t.hom n) y = 0
    rw [← homologyMap_comp, hd, homologyMap_comp]
    change homologyMap (biprod.desc l (-r)) n (homologyMap m.hom n y) = 0
    rw [hy, pairClass_difference, hab, sub_self]
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₂ n) y hz
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (homologyMap c n)).1 inferInstance z
  refine ⟨x, ?_, ?_⟩
  · rw [← hp, homologyMap_comp, homologyMap_comp, homologyMap_comp]
    change homologyMap (biprod.fst : P ⊞ Q ⟶ P) n (homologyMap m.hom n
      (homologyMap S.f n (homologyMap c n x))) = a
    rw [hx, hz, hy, pairClass_fst]
  · rw [← hq, homologyMap_comp, homologyMap_comp, homologyMap_comp]
    change homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n (homologyMap m.hom n
      (homologyMap S.f n (homologyMap c n x))) = b
    rw [hx, hz, hy, pairClass_snd]

end IndexTheory.Index.CochainPairGluing
