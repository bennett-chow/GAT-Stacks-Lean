/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoSquareFourCochain
public import TauCeti.AlgebraicTopology.Cohomology.Relative
/-! # Actual relative mod-two cochains and their simplex values

Precomposition with the original quotient-chain map embeds relative cochains into ambient
simplex values. Its image is precisely the functions vanishing on subspace simplices.
Every finite binary face operation preserves that condition and hence defines an operation
on the original relative cochains. Both its values and naturality are proved explicitly.
-/

public section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
noncomputable section
namespace Smoothability
variable (P : TopPair.{0})
local notation "R" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "C" => P.singularCochainComplex R (ZMod 2) R
local notation "S" => P.singularCochainComplexShortComplex R (ZMod 2) R
local notation "K" => TopCat.toSSet.obj P.fst
local notation "V" => modTwoSimplicialCochainValuesEquiv K

@[expose] def relativeModTwoCochainValues (n : ℕ) : (C).X n →ₗ[ℤ] ModTwoCochainValues K n :=
  (V n).toLinearMap.comp (((S).f.f n).hom.restrictScalars ℤ)

theorem relativeModTwoCochainValues_apply (n : ℕ) (a : (C).X n) :
    relativeModTwoCochainValues P n a = V n ((S).f.f n a) := rfl

theorem relativeModTwoCochainValues_injective (n : ℕ) :
    Function.Injective (relativeModTwoCochainValues P n) := by
  have hs := P.shortExact_singularCochainComplexShortComplex R (ZMod 2) R
  let _ : Mono (S).f := hs.mono_f
  let _ : Mono ((S).f.f n) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat (ZMod 2)) (.up ℕ) n) (S).f
  exact (V n).injective.comp ((ModuleCat.mono_iff_injective ((S).f.f n)).mp inferInstance)

theorem relativeModTwoCochainValues_subspace (n : ℕ) (a : (C).X n)
    (σ : (TopCat.toSSet.obj P.snd) _⦋n⦌) :
    relativeModTwoCochainValues P n a ((TopCat.toSSet.map P.map).app _ σ) = 0 := by
  change V n ((S).f.f n a) ((TopCat.toSSet.map P.map).app _ σ) = 0
  rw [← modTwoSimplicialCochains_map_values (TopCat.toSSet.obj P.snd)
    (TopCat.toSSet.map P.map)]
  have he : (S).g.f n ((S).f.f n a) = 0 :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (S).zero n) a
  change modTwoSimplicialCochainValuesEquiv (TopCat.toSSet.obj P.snd) n
    ((S).g.f n ((S).f.f n a)) σ = 0
  rw [he, map_zero]
  rfl

theorem exists_relativeModTwoCochainValues (n : ℕ) (v : ModTwoCochainValues K n)
    (hv : ∀ σ : (TopCat.toSSet.obj P.snd) _⦋n⦌,
      v ((TopCat.toSSet.map P.map).app _ σ) = 0) :
    ∃ a : (C).X n, relativeModTwoCochainValues P n a = v := by
  let a := (V n).symm v
  have ha : (S).g.f n a = 0 := by
    apply (modTwoSimplicialCochainValuesEquiv (TopCat.toSSet.obj P.snd) n).injective
    funext σ
    change modTwoSimplicialCochainValuesEquiv (TopCat.toSSet.obj P.snd) n
      ((SSet.cochainComplexMap («R» := R) (k := ZMod 2) (M := R)
        (TopCat.toSSet.map P.map)).f n a) σ = _
    rw [modTwoSimplicialCochains_map_values, LinearEquiv.apply_symm_apply, map_zero]
    exact hv σ
  have hs := P.shortExact_singularCochainComplexShortComplex R (ZMod 2) R
  have he := hs.exact.map (HomologicalComplex.eval (ModuleCat (ZMod 2)) (.up ℕ) n)
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp he a ha
  refine ⟨b, ?_⟩
  change V n ((S).f.f n b) = v
  change (S).f.f n b = a at hb
  rw [hb]
  exact (V n).apply_symm_apply _

theorem relativeModTwoCochainValues_d (n : ℕ) (a : (C).X n) :
    relativeModTwoCochainValues P (n + 1) ((C).d n (n + 1) a) =
      modTwoValueDifferential (relativeModTwoCochainValues P n a) := by
  change V (n + 1) ((S).f.f (n + 1) ((C).d n (n + 1) a)) = _
  rw [← HomologicalComplex.Hom.comm_apply, modTwoSimplicialCochains_d_values]
  rfl

theorem relativeModTwoCochainValues_face_vanishes {p q n : ℕ}
    (l : List (ModTwoFacePair p q n)) (a : (C).X p) (b : (C).X q)
    (σ : (TopCat.toSSet.obj P.snd) _⦋n⦌) :
    modTwoFaceEval l (relativeModTwoCochainValues P p a) (relativeModTwoCochainValues P q b)
      ((TopCat.toSSet.map P.map).app _ σ) = 0 := by
  have he := modTwoFaceEval_natural (TopCat.toSSet.map P.map) l
    (relativeModTwoCochainValues P p a) (relativeModTwoCochainValues P q b) σ
  have ha : (fun τ => relativeModTwoCochainValues P p a
      ((TopCat.toSSet.map P.map).app _ τ)) = 0 :=
    funext (relativeModTwoCochainValues_subspace P p a)
  rw [ha, modTwoFaceEval_zero_left] at he
  exact he.symm

@[expose] def relativeModTwoFaceCochain {p q n : ℕ} (l : List (ModTwoFacePair p q n))
    (a : (C).X p) (b : (C).X q) : (C).X n :=
  Classical.choose (exists_relativeModTwoCochainValues P n
    (modTwoFaceEval l (relativeModTwoCochainValues P p a) (relativeModTwoCochainValues P q b))
    (relativeModTwoCochainValues_face_vanishes P l a b))

theorem relativeModTwoFaceCochain_values {p q n : ℕ} (l : List (ModTwoFacePair p q n))
    (a : (C).X p) (b : (C).X q) :
    relativeModTwoCochainValues P n (relativeModTwoFaceCochain P l a b) =
      modTwoFaceEval l (relativeModTwoCochainValues P p a)
        (relativeModTwoCochainValues P q b) :=
  Classical.choose_spec (exists_relativeModTwoCochainValues P n
    (modTwoFaceEval l (relativeModTwoCochainValues P p a) (relativeModTwoCochainValues P q b))
    (relativeModTwoCochainValues_face_vanishes P l a b))


theorem relativeModTwoCochainValues_natural {Q : TopPair.{0}} (f : P ⟶ Q)
    (n : ℕ) (a : (Q.singularCochainComplex R (ZMod 2) R).X n) (σ : K _⦋n⦌) :
    relativeModTwoCochainValues P n
      ((TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f n a) σ =
      relativeModTwoCochainValues Q n a
        ((TopCat.toSSet.map (TopPair.Hom.fst f)).app _ σ) := by
  have he : (S).f.f n
      ((TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f n a) =
      (TopCat.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R)
        (TopPair.Hom.fst f)).f n
          ((Q.singularCochainComplexShortComplex R (ZMod 2) R).f.f n a) := by
    have hcat := (TopPair.singularCochainComplexShortComplexMap («R» := R)
      (k := ZMod 2) (M := R) f).comm₁₂
    rw [TopPair.singularCochainComplexShortComplexMap_τ₁,
      TopPair.singularCochainComplexShortComplexMap_τ₂] at hcat
    have hdeg := HomologicalComplex.congr_hom hcat n
    change (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f n ≫
        (S).f.f n = (Q.singularCochainComplexShortComplex R (ZMod 2) R).f.f n ≫
        (TopCat.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R)
          (TopPair.Hom.fst f)).f n at hdeg
    exact ConcreteCategory.congr_hom hdeg a
  rw [relativeModTwoCochainValues_apply, he]
  exact modTwoSimplicialCochains_map_values K
    (TopCat.toSSet.map (TopPair.Hom.fst f)) n _ σ

theorem relativeModTwoFaceCochain_natural {Q : TopPair.{0}} (f : P ⟶ Q)
    {p q n : ℕ} (l : List (ModTwoFacePair p q n))
    (a : (Q.singularCochainComplex R (ZMod 2) R).X p)
    (b : (Q.singularCochainComplex R (ZMod 2) R).X q) :
    (TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f n
        (relativeModTwoFaceCochain Q l a b) =
      relativeModTwoFaceCochain P l
        ((TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f p a)
        ((TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f q b) := by
  apply relativeModTwoCochainValues_injective P n
  funext σ
  rw [relativeModTwoCochainValues_natural, relativeModTwoFaceCochain_values,
    relativeModTwoFaceCochain_values]
  have ha : relativeModTwoCochainValues P p
      ((TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f p a) =
      fun τ => relativeModTwoCochainValues Q p a
        ((TopCat.toSSet.map (TopPair.Hom.fst f)).app _ τ) :=
    funext (relativeModTwoCochainValues_natural P f p a)
  have hb : relativeModTwoCochainValues P q
      ((TopPair.singularCochainComplexMap («R» := R) (k := ZMod 2) (M := R) f).f q b) =
      fun τ => relativeModTwoCochainValues Q q b
        ((TopCat.toSSet.map (TopPair.Hom.fst f)).app _ τ) :=
    funext (relativeModTwoCochainValues_natural P f q b)
  rw [ha, hb]
  exact (modTwoFaceEval_natural (TopCat.toSSet.map (TopPair.Hom.fst f)) l _ _ σ).symm

end Smoothability
