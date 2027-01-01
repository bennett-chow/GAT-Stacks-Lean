/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCup
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Restrict

/-! # Relative cup products on the original simplicial pairs

This construction retains the pinned relative quotient complex of each simplicial pair. The
Alexander--Whitney coaction descends through that quotient, commutes with pair maps, and
specializes to the original topological relative coaction. No connecting-map or Thom
isomorphism statement is asserted here.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

namespace Smoothability.SimplicialRelativeCup

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

/-- The actual simplicial diagonal followed by Alexander--Whitney, with unit coefficients. -/
@[expose] def alexanderWhitneyDiagonal (K : SSet.{0}) :
    K.chainComplex Rₖ ⟶ K.chainComplex Rₖ ⊗ K.chainComplex Rₖ :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app K ≫
    SSet.chainComplexMap (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K)) (Rₖ ⊗ Rₖ) ≫
      SSet.alexanderWhitney K K Rₖ Rₖ

/-- The simplicial diagonal is natural on the original chain complexes. -/
theorem alexanderWhitneyDiagonal_naturality {K L : SSet.{0}} (f : K ⟶ L) :
    SSet.chainComplexMap f Rₖ ≫ alexanderWhitneyDiagonal k L =
      alexanderWhitneyDiagonal k K ≫
        (SSet.chainComplexMap f Rₖ ⊗ₘ SSet.chainComplexMap f Rₖ) := by
  have hd : f ≫ CartesianMonoidalCategory.lift (𝟙 L) (𝟙 L) =
      CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K) ≫ (f ⊗ₘ f) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hc : SSet.chainComplexMap f Rₖ ≫
      ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app L =
      ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app K ≫
        SSet.chainComplexMap f (Rₖ ⊗ Rₖ) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).naturality f
  have hm : SSet.chainComplexMap f (Rₖ ⊗ Rₖ) ≫
      SSet.chainComplexMap (CartesianMonoidalCategory.lift (𝟙 L) (𝟙 L)) (Rₖ ⊗ Rₖ) =
      SSet.chainComplexMap (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K)) (Rₖ ⊗ Rₖ) ≫
        SSet.chainComplexMap (f ⊗ₘ f) (Rₖ ⊗ Rₖ) := by
    simpa only [CategoryTheory.Functor.map_comp] using
      congrArg ((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj (Rₖ ⊗ Rₖ)).map hd
  unfold alexanderWhitneyDiagonal
  calc
    _ = (((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app K ≫
        SSet.chainComplexMap f (Rₖ ⊗ Rₖ)) ≫
      (SSet.chainComplexMap (CartesianMonoidalCategory.lift (𝟙 L) (𝟙 L)) (Rₖ ⊗ Rₖ) ≫
        SSet.alexanderWhitney L L Rₖ Rₖ) := by rw [← hc, Category.assoc]
    _ = _ := by
      simp only [Category.assoc]
      rw [← Category.assoc (SSet.chainComplexMap f (Rₖ ⊗ Rₖ)), hm]
      simp only [Category.assoc]
      rw [SSet.alexanderWhitney_naturality]

/-- The simplicial diagonal on a singular complex is the original singular diagonal. -/
theorem alexanderWhitneyDiagonal_toSSet (X : TopCat.{0}) :
    alexanderWhitneyDiagonal k (TopCat.toSSet.obj X) =
      X.alexanderWhitneyDiagonal (λ_ Rₖ).inv := by
  have hd : TopCat.toSSet.map (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)) ≫
      CartesianMonoidalCategory.prodComparison TopCat.toSSet X X =
      CartesianMonoidalCategory.lift (𝟙 (TopCat.toSSet.obj X))
        (𝟙 (TopCat.toSSet.obj X)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [← CategoryTheory.Functor.map_comp]
  simp only [alexanderWhitneyDiagonal, TauCeti.alexanderWhitneyDiagonal_def,
    TopCat.alexanderWhitney_def]
  rw [← CategoryTheory.Functor.map_comp_assoc, hd]
  rfl

variable (P : SSetPair.{0})

/-- Quotienting the first diagonal factor kills every chain from the subspace. -/
theorem relativeAlexanderWhitney_condition :
    SSet.chainComplexMap P.hom Rₖ ≫ alexanderWhitneyDiagonal k P.right ≫
      (P.chainComplexπ Rₖ ⊗ₘ 𝟙 _) = 0 := by
  erw [← Category.assoc, alexanderWhitneyDiagonal_naturality, Category.assoc,
    tensorHom_comp_tensorHom, P.chainComplex_condition]
  erw [Smoothability.moduleChainTensor_zero_left k, comp_zero]

/-- The coaction on the original relative simplicial chain quotient. -/
@[expose] def relativeAlexanderWhitney :
    P.chainComplex Rₖ ⟶ P.chainComplex Rₖ ⊗ P.right.chainComplex Rₖ :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex Rₖ)
    (alexanderWhitneyDiagonal k P.right ≫ (P.chainComplexπ Rₖ ⊗ₘ 𝟙 _))
    (relativeAlexanderWhitney_condition k P)).val

/-- The quotient presentation computes the descended coaction. -/
theorem chainComplexπ_relativeAlexanderWhitney :
    P.chainComplexπ Rₖ ≫ relativeAlexanderWhitney k P =
      alexanderWhitneyDiagonal k P.right ≫ (P.chainComplexπ Rₖ ⊗ₘ 𝟙 _) :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplex Rₖ) _
    (relativeAlexanderWhitney_condition k P)).property

/-- The descended relative coaction commutes with every original simplicial pair map. -/
theorem relativeAlexanderWhitney_naturality {Q : SSetPair.{0}} (f : P ⟶ Q) :
    SSetPair.chainComplexMap f Rₖ ≫ relativeAlexanderWhitney k Q =
      relativeAlexanderWhitney k P ≫
        (SSetPair.chainComplexMap f Rₖ ⊗ₘ SSet.chainComplexMap f.right Rₖ) := by
  apply (cancel_epi (P.chainComplexπ Rₖ)).mp
  erw [← Category.assoc, ← SSetPair.chainComplexπ_naturality, Category.assoc,
    chainComplexπ_relativeAlexanderWhitney, ← Category.assoc]
  erw [alexanderWhitneyDiagonal_naturality, Category.assoc, tensorHom_comp_tensorHom]
  erw [← Category.assoc, chainComplexπ_relativeAlexanderWhitney]
  simp only [Category.assoc]
  erw [tensorHom_comp_tensorHom, ← SSetPair.chainComplexπ_naturality, Category.comp_id]

/-- Arbitrary cochains, including Mayer--Vietoris lifting cochains, pull back with cup. -/
theorem relativeCupCochain_naturality {Q : SSetPair.{0}} (f : P ⟶ Q)
    (p q n : ℕ) (h : p + q = n)
    (a : (Q.chainComplex Rₖ).X p ⟶ Rₖ)
    (b : (Q.right.chainComplex Rₖ).X q ⟶ Rₖ) :
    TauCeti.ChainComplex.cupCochain k (relativeAlexanderWhitney k P) (λ_ Rₖ).hom
        p q n h ((SSetPair.chainComplexMap f Rₖ).f p ≫ a)
          ((SSet.chainComplexMap f.right Rₖ).f q ≫ b) =
      (SSetPair.chainComplexMap f Rₖ).f n ≫
        TauCeti.ChainComplex.cupCochain k (relativeAlexanderWhitney k Q) (λ_ Rₖ).hom
          p q n h a b :=
  TauCeti.ChainComplex.cupCochain_naturality (relativeAlexanderWhitney k Q) (λ_ Rₖ).hom
    (relativeAlexanderWhitney k P) (SSetPair.chainComplexMap f Rₖ)
    (SSetPair.chainComplexMap f Rₖ) (SSet.chainComplexMap f.right Rₖ)
    (relativeAlexanderWhitney_naturality k P f) p q n h a b

/-- Restriction to any ambient subcomplex preserves cup on actual cochain representatives. -/
theorem relativeCupCochain_restrict (S : P.right.Subcomplex)
    (p q n : ℕ) (h : p + q = n)
    (a : (P.chainComplex Rₖ).X p ⟶ Rₖ)
    (b : (P.right.chainComplex Rₖ).X q ⟶ Rₖ) :
    TauCeti.ChainComplex.cupCochain k (relativeAlexanderWhitney k (P.restrict S))
        (λ_ Rₖ).hom p q n h
        ((SSetPair.chainComplexMap (P.restrictι S) Rₖ).f p ≫ a)
        ((SSet.chainComplexMap S.ι Rₖ).f q ≫ b) =
      (SSetPair.chainComplexMap (P.restrictι S) Rₖ).f n ≫
        TauCeti.ChainComplex.cupCochain k (relativeAlexanderWhitney k P) (λ_ Rₖ).hom
          p q n h a b := by
  have he := relativeCupCochain_naturality k (P.restrict S) (P.restrictι S) p q n h a b
  rw [SSetPair.restrictι_right] at he
  convert he using 1
  rfl

/-- Cup on the original relative simplicial cohomology objects. -/
@[expose] def relativeCup (p q n : ℕ) (h : p + q = n) :
    ((P.chainComplex Rₖ).linearYonedaObj k Rₖ).homology p →ₗ[k]
      ((P.right.chainComplex Rₖ).linearYonedaObj k Rₖ).homology q →ₗ[k]
        ((P.chainComplex Rₖ).linearYonedaObj k Rₖ).homology n :=
  TauCeti.ChainComplex.cup k (relativeAlexanderWhitney k P) (λ_ Rₖ).hom p q n h

/-- The relative cup product is natural on original simplicial cohomology. -/
theorem relativeCup_naturality {Q : SSetPair.{0}} (f : P ⟶ Q)
    (p q n : ℕ) (h : p + q = n)
    (a : ((Q.chainComplex Rₖ).linearYonedaObj k Rₖ).homology p)
    (b : ((Q.right.chainComplex Rₖ).linearYonedaObj k Rₖ).homology q) :
    relativeCup k P p q n h
        (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
          (SSetPair.chainComplexMap f Rₖ).op) p a)
        (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
          (SSet.chainComplexMap f.right Rₖ).op) q b) =
      homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
        (SSetPair.chainComplexMap f Rₖ).op) n (relativeCup k Q p q n h a b) :=
  TauCeti.ChainComplex.cup_naturality (relativeAlexanderWhitney k Q) (λ_ Rₖ).hom
    (relativeAlexanderWhitney k P) (SSetPair.chainComplexMap f Rₖ)
    (SSetPair.chainComplexMap f Rₖ) (SSet.chainComplexMap f.right Rₖ)
    (relativeAlexanderWhitney_naturality k P f) p q n h a b

/-- On a singular pair the coaction equals the existing topological relative coaction. -/
theorem relativeAlexanderWhitney_toSSetPair (Q : TopPair.{0}) :
    relativeAlexanderWhitney k (TopPair.toSSetPair.obj Q) =
      Smoothability.relativeAlexanderWhitney k Q := by
  apply (cancel_epi (Q.singularChainComplexπ Rₖ)).mp
  erw [Smoothability.singularChainComplexπ_relativeAlexanderWhitney]
  change (TopPair.toSSetPair.obj Q).chainComplexπ Rₖ ≫
      relativeAlexanderWhitney k (TopPair.toSSetPair.obj Q) = _
  erw [chainComplexπ_relativeAlexanderWhitney, alexanderWhitneyDiagonal_toSSet]
  rfl

/-- The new simplicial cup specializes to the original topological relative cup. -/
theorem relativeCup_toSSetPair (Q : TopPair.{0})
    (p q n : ℕ) (h : p + q = n)
    (a : Q.singularCohomology Rₖ k Rₖ p)
    (b : Q.fst.singularCohomology Rₖ k Rₖ q) :
    relativeCup k (TopPair.toSSetPair.obj Q) p q n h a b =
      Smoothability.relativeSingularCup k Q p q n h a b := by
  unfold relativeCup Smoothability.relativeSingularCup
  rw [relativeAlexanderWhitney_toSSetPair]
  rfl

end Smoothability.SimplicialRelativeCup
