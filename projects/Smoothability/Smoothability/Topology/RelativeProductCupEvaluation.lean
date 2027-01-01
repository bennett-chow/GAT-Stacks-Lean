/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductAlexanderWhitney
public import TauCeti.AlgebraicTopology.Singular.KoszulBraiding
public import TauCeti.Algebra.Homology.Monoidal.Homology.Braiding
import all TauCeti.AlgebraicTopology.SimplicialSet.KoszulBraiding
import all TauCeti.AlgebraicTopology.Singular.KoszulBraiding
import all TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
import all TauCeti.AlgebraicTopology.Singular.EilenbergZilber

/-! # Reversed relative product Alexander--Whitney compatibility -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex
open scoped TensorProduct

noncomputable section

namespace Smoothability.RelativeProductAlexanderWhitney

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

theorem simplicialShuffleAlexanderWhitneyHomotopy_hom_naturality
    {K K' L L' : SSet.{0}} (f : K ⟶ K') (g : L ⟶ L') (i j : ℕ) :
    (SSet.chainComplexMap f Rₖ ⊗ₘ SSet.chainComplexMap g Rₖ).f i ≫
        (SSet.shuffleAlexanderWhitneyHomotopy K' L' Rₖ Rₖ).hom i j =
      (SSet.shuffleAlexanderWhitneyHomotopy K L Rₖ Rₖ).hom i j ≫
        (SSet.chainComplexMap f Rₖ ⊗ₘ SSet.chainComplexMap g Rₖ).f j := by
  unfold SSet.shuffleAlexanderWhitneyHomotopy
  exact SSet.tensorChainComplexHomotopy_hom_naturality
    (C := ModuleCat.{0} k) (R := Rₖ) (S := Rₖ) (R' := Rₖ) (S' := Rₖ)
    _ _ _ _ _ f g i j

private theorem simplicialAlexanderWhitneyKoszulBraiding_f_naturality
    {K K' L L' : SSet.{0}} (f : K ⟶ K') (g : L ⟶ L') (i : ℕ) :
    (SSet.chainComplexMap (f ⊗ₘ g) (Rₖ ⊗ Rₖ : ModuleCat k)).f i ≫
        ((SSet.alexanderWhitney K' L' Rₖ Rₖ).f i ≫
          (TauCeti.NatChainComplex.koszulBraidingHom
            (K'.chainComplex Rₖ) (L'.chainComplex Rₖ)).f i) =
      ((SSet.alexanderWhitney K L Rₖ Rₖ).f i ≫
        (TauCeti.NatChainComplex.koszulBraidingHom
          (K.chainComplex Rₖ) (L.chainComplex Rₖ)).f i) ≫
        (SSet.chainComplexMap g Rₖ ⊗ₘ SSet.chainComplexMap f Rₖ).f i := by
  have hfront :
      SSet.chainComplexMap (f ⊗ₘ g) (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          (SSet.alexanderWhitney K' L' Rₖ Rₖ ≫
            TauCeti.NatChainComplex.koszulBraidingHom
              (K'.chainComplex Rₖ) (L'.chainComplex Rₖ)) =
        (SSet.alexanderWhitney K L Rₖ Rₖ ≫
          TauCeti.NatChainComplex.koszulBraidingHom
            (K.chainComplex Rₖ) (L.chainComplex Rₖ)) ≫
          (SSet.chainComplexMap g Rₖ ⊗ₘ SSet.chainComplexMap f Rₖ) := by
    rw [← Category.assoc, SSet.alexanderWhitney_naturality, Category.assoc]
    erw [TauCeti.NatChainComplex.koszulBraidingHom_naturality, Category.assoc]
    rfl
  simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i) hfront

private theorem simplicialBraidingAlexanderWhitney_f_naturality
    {K K' L L' : SSet.{0}} (f : K ⟶ K') (g : L ⟶ L') (i : ℕ) :
    (SSet.chainComplexMap (f ⊗ₘ g) (Rₖ ⊗ Rₖ : ModuleCat k)).f i ≫
        ((SSet.chainComplexMap (β_ K' L').hom (Rₖ ⊗ Rₖ : ModuleCat k)).f i ≫
          (SSet.alexanderWhitney L' K' Rₖ Rₖ).f i) =
      ((SSet.chainComplexMap (β_ K L).hom (Rₖ ⊗ Rₖ : ModuleCat k)).f i ≫
        (SSet.alexanderWhitney L K Rₖ Rₖ).f i) ≫
        (SSet.chainComplexMap g Rₖ ⊗ₘ SSet.chainComplexMap f Rₖ).f i := by
  have hback :
      SSet.chainComplexMap (f ⊗ₘ g) (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          (SSet.chainComplexMap (β_ K' L').hom (Rₖ ⊗ Rₖ : ModuleCat k) ≫
            SSet.alexanderWhitney L' K' Rₖ Rₖ) =
        (SSet.chainComplexMap (β_ K L).hom (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          SSet.alexanderWhitney L K Rₖ Rₖ) ≫
          (SSet.chainComplexMap g Rₖ ⊗ₘ SSet.chainComplexMap f Rₖ) := by
    rw [← CategoryTheory.Functor.map_comp_assoc, BraidedCategory.braiding_naturality,
      CategoryTheory.Functor.map_comp_assoc, SSet.alexanderWhitney_naturality,
      Category.assoc]
  simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i) hback

theorem simplicialAlexanderWhitneyKoszulBraidingHomotopy_hom_naturality
    {K K' L L' : SSet.{0}} (f : K ⟶ K') (g : L ⟶ L') (i j : ℕ) :
    (SSet.chainComplexMap (f ⊗ₘ g) (Rₖ ⊗ Rₖ : ModuleCat k)).f i ≫
        (SSet.alexanderWhitneyKoszulBraidingHomotopy K' L' Rₖ Rₖ).hom i j =
      (SSet.alexanderWhitneyKoszulBraidingHomotopy K L Rₖ Rₖ).hom i j ≫
        (SSet.chainComplexMap g Rₖ ⊗ₘ SSet.chainComplexMap f Rₖ).f j := by
  simp only [SSet.alexanderWhitneyKoszulBraidingHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, zero_add,
    Homotopy.compLeft_hom, Homotopy.compRight_hom, Homotopy.symm_hom,
    Preadditive.comp_add, Preadditive.add_comp]
  apply congrArg₂ (· + ·)
  · simp only [Preadditive.comp_neg, Preadditive.neg_comp]
    congr 1
    simp only [HomologicalComplex.comp_f]
    rw [← Category.assoc,
      simplicialAlexanderWhitneyKoszulBraiding_f_naturality k f g i, Category.assoc,
      simplicialShuffleAlexanderWhitneyHomotopy_hom_naturality k g f i j]
    simp only [Category.assoc]
  · rw [← Category.assoc,
      SSet.prodChainComplexHomotopy_hom_naturality
        (C := ModuleCat.{0} k) (T := (Rₖ ⊗ Rₖ : ModuleCat k))
        (T' := (Rₖ ⊗ Rₖ : ModuleCat k)) _ _ _ _ _ f g i j]
    simp only [HomologicalComplex.comp_f]
    rw [Category.assoc, simplicialBraidingAlexanderWhitney_f_naturality k f g j]
    simp only [Category.assoc]

theorem alexanderWhitneyKoszulBraidingHomotopy_hom_naturality
    {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map (f ⊗ₘ g)) (Rₖ ⊗ Rₖ : ModuleCat k)).f i ≫
        (TopCat.alexanderWhitneyKoszulBraidingHomotopy X' Y' Rₖ Rₖ).hom i j =
      (TopCat.alexanderWhitneyKoszulBraidingHomotopy X Y Rₖ Rₖ).hom i j ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) Rₖ ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ).f j := by
  have hc :
      SSet.chainComplexMap (TopCat.toSSet.map (f ⊗ₘ g)) (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          SSet.chainComplexMap
            (CartesianMonoidalCategory.prodComparison TopCat.toSSet X' Y')
            (Rₖ ⊗ Rₖ : ModuleCat k) =
        SSet.chainComplexMap
            (CartesianMonoidalCategory.prodComparison TopCat.toSSet X Y)
            (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          SSet.chainComplexMap (TopCat.toSSet.map f ⊗ₘ TopCat.toSSet.map g)
            (Rₖ ⊗ Rₖ : ModuleCat k) := by
    rw [← Functor.map_comp, CartesianMonoidalCategory.prodComparison_natural,
      Functor.map_comp]
  have hcf := congrArg (fun t => t.f i) hc
  simp only [HomologicalComplex.comp_f] at hcf
  simp only [TopCat.alexanderWhitneyKoszulBraidingHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, zero_add, add_zero, Homotopy.compLeft_hom]
  rw [← Category.assoc, hcf, Category.assoc,
    simplicialAlexanderWhitneyKoszulBraidingHomotopy_hom_naturality]
  simp only [Category.assoc]

@[expose] def shuffleOppositeAlexanderWhitneyHomotopy (X Y : TopCat.{0}) :
    Homotopy
      (TopCat.shuffle X Y Rₖ Rₖ ≫
        ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (β_ Rₖ Rₖ).hom).app
          (TopCat.toSSet.obj (X ⊗ Y)) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (β_ X Y).hom) (Rₖ ⊗ Rₖ : ModuleCat k) ≫
        TopCat.alexanderWhitney Y X Rₖ Rₖ)
      (TauCeti.NatChainComplex.koszulBraidingHom
        ((TopCat.toSSet.obj X).chainComplex Rₖ)
        ((TopCat.toSSet.obj Y).chainComplex Rₖ)) :=
  ((TopCat.alexanderWhitneyKoszulBraidingHomotopy X Y Rₖ Rₖ).compLeft
      (TopCat.shuffle X Y Rₖ Rₖ)).symm.trans
    ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      ((TopCat.shuffleAlexanderWhitneyHomotopy X Y Rₖ Rₖ).compRightId _))

theorem shuffleOppositeAlexanderWhitneyHomotopy_hom_naturality
    {X X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map g) Rₖ).f i ≫
          (shuffleOppositeAlexanderWhitneyHomotopy k X' Y').hom i j =
      (shuffleOppositeAlexanderWhitneyHomotopy k X Y).hom i j ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) Rₖ ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ).f j := by
  have hs := congrArg (fun t => t.f i) (TopCat.shuffle_naturality f g Rₖ Rₖ)
  have hb := congrArg (fun t => t.f j)
    (TauCeti.NatChainComplex.koszulBraidingHom_naturality
      ((TopCat.toSSet.obj X).chainComplex Rₖ)
      ((TopCat.toSSet.obj Y).chainComplex Rₖ)
      (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ)
      (SSet.chainComplexMap (TopCat.toSSet.map g) Rₖ))
  simp only [HomologicalComplex.comp_f] at hs hb
  simp only [shuffleOppositeAlexanderWhitneyHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, zero_add, Homotopy.compLeft_hom,
    Homotopy.compRightId_hom, Homotopy.symm_hom,
    Preadditive.comp_add, Preadditive.add_comp]
  apply congrArg₂ (· + ·)
  · simp only [Preadditive.comp_neg, Preadditive.neg_comp]
    congr 1
    rw [← Category.assoc, hs, Category.assoc,
      alexanderWhitneyKoszulBraidingHomotopy_hom_naturality]
    simp only [Category.assoc]
  · rw [← Category.assoc, shuffleAlexanderWhitneyHomotopy_hom_naturality,
      Category.assoc]
    erw [hb]
    simp only [Category.assoc]
    rfl

variable (X : TopCat.{0}) (P : TopPair.{0})

@[expose] def relativeProductOppositeAlexanderWhitney :
    (topPairProdLeft X P).singularChainComplex Rₖ ⟶
      P.singularChainComplex Rₖ ⊗ (TopCat.toSSet.obj X).chainComplex Rₖ :=
  relativeAlexanderWhitney k (topPairProdLeft X P) ≫
    (TopPair.singularChainComplexMap (topPairProdLeftSnd X P) Rₖ ⊗ₘ
      SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.fst : C(X × P.fst, X)))) Rₖ)

theorem alexanderWhitneyDiagonal_snd_fst (Y : TopCat.{0}) :
    (X ⊗ Y).alexanderWhitneyDiagonal (λ_ Rₖ).inv ≫
        (SSet.chainComplexMap (TopCat.toSSet.map
          (CartesianMonoidalCategory.snd X Y)) Rₖ ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map
          (CartesianMonoidalCategory.fst X Y)) Rₖ) =
      ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app
          (TopCat.toSSet.obj (X ⊗ Y)) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (β_ X Y).hom) (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          TopCat.alexanderWhitney Y X Rₖ Rₖ := by
  have hdiag :
      CartesianMonoidalCategory.lift (𝟙 (X ⊗ Y)) (𝟙 (X ⊗ Y)) ≫
          (CartesianMonoidalCategory.snd X Y ⊗ₘ CartesianMonoidalCategory.fst X Y) =
        (β_ X Y).hom := by
    apply TopCat.ext
    intro z
    rfl
  have hD := TopCat.alexanderWhitney_naturality
    (CartesianMonoidalCategory.snd X Y) (CartesianMonoidalCategory.fst X Y) Rₖ Rₖ
  rw [TauCeti.alexanderWhitneyDiagonal_def]
  simp only [Category.assoc]
  erw [← hD, ← Functor.map_comp_assoc, ← TopCat.toSSet.map_comp, hdiag]
  rfl

theorem quotient_relativeProductOppositeAlexanderWhitney :
    (topPairProdLeft X P).singularChainComplexπ Rₖ ≫
        relativeProductOppositeAlexanderWhitney k X P =
      ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app
          (TopCat.toSSet.obj (X ⊗ P.fst)) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (β_ X P.fst).hom)
          (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          TopCat.alexanderWhitney P.fst X Rₖ Rₖ ≫
            (P.singularChainComplexπ Rₖ ⊗ₘ 𝟙 _) := by
  have ht :
      (SSet.chainComplexMap (TopCat.toSSet.map
          (CartesianMonoidalCategory.snd X P.fst)) Rₖ ≫
        P.singularChainComplexπ Rₖ) ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map
            (CartesianMonoidalCategory.fst X P.fst)) Rₖ =
      (SSet.chainComplexMap (TopCat.toSSet.map
          (CartesianMonoidalCategory.snd X P.fst)) Rₖ ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map
          (CartesianMonoidalCategory.fst X P.fst)) Rₖ) ≫
        (P.singularChainComplexπ Rₖ ⊗ₘ 𝟙 _) := by
    erw [tensorHom_comp_tensorHom, Category.comp_id]
  have hD :
      (X ⊗ P.fst).alexanderWhitneyDiagonal (λ_ Rₖ).inv ≫
          (SSet.chainComplexMap (TopCat.toSSet.map
            (CartesianMonoidalCategory.snd X P.fst)) Rₖ ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map
            (CartesianMonoidalCategory.fst X P.fst)) Rₖ) =
        ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app
            (TopCat.toSSet.obj (X ⊗ P.fst)) ≫
          SSet.chainComplexMap (TopCat.toSSet.map (β_ X P.fst).hom)
            (Rₖ ⊗ Rₖ : ModuleCat k) ≫
            TopCat.alexanderWhitney P.fst X Rₖ Rₖ :=
    alexanderWhitneyDiagonal_snd_fst k X P.fst
  erw [relativeProductOppositeAlexanderWhitney, ← Category.assoc,
    singularChainComplexπ_relativeAlexanderWhitney, Category.assoc]
  erw [tensorHom_comp_tensorHom, Category.id_comp,
    ← TopPair.singularChainComplexπ_pair_naturality]
  change (X ⊗ P.fst).alexanderWhitneyDiagonal (λ_ Rₖ).inv ≫
      ((SSet.chainComplexMap (TopCat.toSSet.map
        (CartesianMonoidalCategory.snd X P.fst)) Rₖ ≫ P.singularChainComplexπ Rₖ) ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map
            (CartesianMonoidalCategory.fst X P.fst)) Rₖ) = _
  erw [ht, ← Category.assoc, hD]
  simp only [Category.assoc]

theorem quotient_unitor_relativeProductOppositeAlexanderWhitney :
    (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ : ModuleCat k) ≫
        ((SSetPair.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).hom).app
          (TopPair.toSSetPair.obj (topPairProdLeft X P)) ≫
        relativeProductOppositeAlexanderWhitney k X P =
      ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (β_ Rₖ Rₖ).hom).app
          (TopCat.toSSet.obj (X ⊗ P.fst)) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (β_ X P.fst).hom)
          (Rₖ ⊗ Rₖ : ModuleCat k) ≫
          TopCat.alexanderWhitney P.fst X Rₖ Rₖ ≫
            (P.singularChainComplexπ Rₖ ⊗ₘ 𝟙 _) := by
  have hc := TopPair.singularChainComplexπ_coefficient_naturality
    (topPairProdLeft X P) (λ_ Rₖ).hom
  rw [TauCeti.singularChainComplexFunctor_map_app] at hc
  have hunit :
      ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).hom).app
          (TopCat.toSSet.obj (X ⊗ P.fst)) ≫
        ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map (λ_ Rₖ).inv).app
          (TopCat.toSSet.obj (X ⊗ P.fst)) = 𝟙 _ :=
    (((SSet.chainComplexFunctor (ModuleCat.{0} k)).mapIso (λ_ Rₖ)).app
      (TopCat.toSSet.obj (X ⊗ P.fst))).hom_inv_id
  have hb : (β_ Rₖ Rₖ).hom = 𝟙 (Rₖ ⊗ Rₖ : ModuleCat k) := by
    apply (cancel_mono (λ_ Rₖ).hom).mp
    erw [braiding_leftUnitor, unitors_equal, Category.id_comp]
    rfl
  erw [hb, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  erw [← Category.assoc, ← hc, Category.assoc,
    quotient_relativeProductOppositeAlexanderWhitney, ← Category.assoc, hunit,
    Category.id_comp]

theorem relativeShuffleOppositeAlexanderWhitneyHomotopy_condition (i j : ℕ) :
    (relativeProductChainSequence k X P).f.f i ≫
        (shuffleOppositeAlexanderWhitneyHomotopy k X P.fst).hom i j ≫
          (P.singularChainComplexπ Rₖ ⊗ₘ 𝟙 _).f j = 0 := by
  have hid : SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) Rₖ =
      𝟙 ((TopCat.toSSet.obj X).chainComplex Rₖ) := by
    change ((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj Rₖ).map
      (TopCat.toSSet.map (𝟙 X)) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hn := shuffleOppositeAlexanderWhitneyHomotopy_hom_naturality k
    (𝟙 X) P.map i j
  rw [hid] at hn
  have hz :
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) Rₖ ⊗ₘ
          𝟙 ((TopCat.toSSet.obj X).chainComplex Rₖ)) ≫
        (P.singularChainComplexπ Rₖ ⊗ₘ 𝟙 _) = 0 := by
    erw [tensorHom_comp_tensorHom, Category.id_comp,
      P.chainComplexMap_comp_singularChainComplexπ, moduleChainTensor_zero_left]
  change (relativeProductChainSequence k X P).f.f i ≫
      (shuffleOppositeAlexanderWhitneyHomotopy k X P.fst).hom i j =
    (shuffleOppositeAlexanderWhitneyHomotopy k X P.snd).hom i j ≫
      (SSet.chainComplexMap (TopCat.toSSet.map P.map) Rₖ ⊗ₘ
        𝟙 ((TopCat.toSSet.obj X).chainComplex Rₖ)).f j at hn
  erw [← Category.assoc, hn, Category.assoc, ← HomologicalComplex.comp_f,
    hz, HomologicalComplex.zero_f, comp_zero]

@[expose] def relativeShuffleOppositeAlexanderWhitneyHomotopy :
    Homotopy
      (relativeShuffleUnit k X P ≫ relativeProductOppositeAlexanderWhitney k X P)
      (TauCeti.NatChainComplex.koszulBraidingHom
        ((TopCat.toSSet.obj X).chainComplex Rₖ) (P.singularChainComplex Rₖ)) :=
  Homotopy.descCokernel (shuffleOppositeAlexanderWhitneyHomotopy k X P.fst)
    (relativeProductChainSequence k X P).f (relativeProductChainSequence k X P).g
    (P.singularChainComplexπ Rₖ ⊗ₘ 𝟙 _)
    (fun n => by
      erw [← HomologicalComplex.comp_f, (relativeProductChainSequence k X P).zero,
        HomologicalComplex.zero_f])
    (fun n => ((HomologicalComplex.shortExact_iff_degreewise_shortExact
      (relativeProductChainSequence k X P)).mp
        (shortExact_relativeProductChainSequence k X P) n).gIsCokernel)
    (relativeShuffleOppositeAlexanderWhitneyHomotopy_condition k X P)
    (by
      simp only [relativeShuffleUnit, Category.assoc]
      erw [← Category.assoc, relativeProductChainSequence_g_relativeShuffle,
        Category.assoc, quotient_unitor_relativeProductOppositeAlexanderWhitney])
    (by
      exact TauCeti.NatChainComplex.koszulBraidingHom_naturality
        ((TopCat.toSSet.obj X).chainComplex Rₖ)
        ((TopCat.toSSet.obj P.fst).chainComplex Rₖ)
        (𝟙 _) (P.singularChainComplexπ Rₖ))

theorem relativeSingularCup_projection_comparison (p q n : ℕ) (h : p + q = n)
    (u : P.singularCohomology Rₖ k Rₖ p)
    (a : X.singularCohomology Rₖ k Rₖ q) :
    relativeSingularCup k (topPairProdLeft X P) p q n h
        (TopPair.singularCohomologyMap (topPairProdLeftSnd X P) p u)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(X × P.fst, X))) q a) =
      TauCeti.ChainComplex.cup k (relativeProductOppositeAlexanderWhitney k X P)
        (λ_ Rₖ).hom p q n h u a := by
  have he := TauCeti.ChainComplex.cup_naturality
    (relativeProductOppositeAlexanderWhitney k X P) (λ_ Rₖ).hom
    (relativeAlexanderWhitney k (topPairProdLeft X P)) (𝟙 _)
    (TopPair.singularChainComplexMap (topPairProdLeftSnd X P) Rₖ)
    (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.fst : C(X × P.fst, X)))) Rₖ)
    (by rw [Category.id_comp]; rfl) p q n h u a
  simp only [op_id] at he
  erw [CategoryTheory.Functor.map_id, homologyMap_id, ModuleCat.id_apply] at he
  exact he

theorem relativeKronecker_projection_cup_cross_four (q n : ℕ) (h : q + 4 = n)
    (u : P.singularCohomology Rₖ k Rₖ 4)
    (a : X.singularCohomology Rₖ k Rₖ q) :
    homologyCross ((TopCat.toSSet.obj X).chainComplex Rₖ)
        (P.singularChainComplex Rₖ) q 4 n h ≫
      homologyMap (relativeShuffleUnit k X P) n ≫
        TauCeti.ChainComplex.kronecker k
          ((topPairProdLeft X P).singularChainComplex Rₖ) Rₖ n
          (TauCeti.ChainComplex.cup k (relativeProductOppositeAlexanderWhitney k X P)
            (λ_ Rₖ).hom 4 q n (by omega) u a) =
      (β_ (((TopCat.toSSet.obj X).chainComplex Rₖ).homology q)
        ((P.singularChainComplex Rₖ).homology 4)).hom ≫
        (TauCeti.ChainComplex.kronecker k (P.singularChainComplex Rₖ) Rₖ 4 u ⊗ₘ
          TauCeti.ChainComplex.kronecker k
            ((TopCat.toSSet.obj X).chainComplex Rₖ) Rₖ q a) ≫ (λ_ Rₖ).hom := by
  let A := (TopCat.toSSet.obj X).chainComplex Rₖ
  let B := P.singularChainComplex Rₖ
  let Q := (topPairProdLeft X P).singularChainComplex Rₖ
  let D := relativeProductOppositeAlexanderWhitney k X P
  let κ := TauCeti.NatChainComplex.koszulBraidingHom A B
  let s := relativeShuffleUnit k X P
  let t := TauCeti.ChainComplex.cup k (𝟙 (HomologicalComplex.tensorObj B A))
    (λ_ Rₖ).hom 4 q n (by omega) u a
  have hp := TauCeti.ChainComplex.cup_precomp D (λ_ Rₖ).hom s
    4 q n (by omega) u a
  have hh := TauCeti.ChainComplex.cup_eq_of_homotopy (s ≫ D) (λ_ Rₖ).hom
    (relativeShuffleOppositeAlexanderWhitneyHomotopy k X P) 4 q n (by omega) u a
  have hs := TauCeti.ChainComplex.kronecker_naturality (k := k)
    (X := Q) (Y := Rₖ) s n
    (TauCeti.ChainComplex.cup k D (λ_ Rₖ).hom 4 q n (by omega) u a)
  have hks : homologyMap s n ≫
        TauCeti.ChainComplex.kronecker k Q Rₖ n
          (TauCeti.ChainComplex.cup k D (λ_ Rₖ).hom 4 q n (by omega) u a) =
      TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) Rₖ n
        (TauCeti.ChainComplex.cup k κ (λ_ Rₖ).hom 4 q n (by omega) u a) :=
    hs.symm.trans (congrArg
      (TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) Rₖ n)
      (hp.symm.trans hh))
  have hpκ := TauCeti.ChainComplex.cup_precomp
    (𝟙 (HomologicalComplex.tensorObj B A)) (λ_ Rₖ).hom κ
    4 q n (by omega) u a
  rw [Category.comp_id] at hpκ
  have hkκ :
      TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) Rₖ n
        (TauCeti.ChainComplex.cup k κ (λ_ Rₖ).hom 4 q n (by omega) u a) =
      homologyMap κ n ≫
        TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj B A) Rₖ n t :=
    (congrArg
      (TauCeti.ChainComplex.kronecker k (HomologicalComplex.tensorObj A B) Rₖ n)
      hpκ).trans (TauCeti.ChainComplex.kronecker_naturality κ n t)
  have hsign : (-1 : ℤ) ^ (q * 4) = 1 := by
    rw [Nat.mul_comm q 4, pow_mul]
    norm_num
  change homologyCross A B q 4 n h ≫ homologyMap s n ≫
      TauCeti.ChainComplex.kronecker k Q Rₖ n
        (TauCeti.ChainComplex.cup k D (λ_ Rₖ).hom 4 q n (by omega) u a) = _
  rw [hks, hkκ, ← Category.assoc,
    TauCeti.NatChainComplex.homologyCross_comp_homologyMap_koszulBraidingHom,
    hsign, one_smul, Category.assoc]
  exact congrArg ((β_ (A.homology q) (B.homology 4)).hom ≫ ·)
    (kronecker_tensorCup k B A Rₖ Rₖ Rₖ (λ_ Rₖ).hom
      4 q n (by omega) u a)

theorem relativeModuleEvaluation_projection_cup_cross_four
    (q n : ℕ) (h : q + 4 = n)
    (u : P.singularCohomology Rₖ k Rₖ 4)
    (a : X.singularCohomology Rₖ k Rₖ q)
    (b : singularModuleHomology k q X) (z : relativeModuleHomology k P 4) :
    relativeModuleEvaluation k (topPairProdLeft X P) n
        (relativeSingularCup k (topPairProdLeft X P) 4 q n (by omega)
          (TopPair.singularCohomologyMap (topPairProdLeftSnd X P) 4 u)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.fst : C(X × P.fst, X))) q a))
        (relativeModuleHomologyCross k X P q 4 n h (b ⊗ₜ[k] z)) =
      singularModuleEvaluation k q a b * relativeModuleEvaluation k P 4 u z := by
  rw [relativeSingularCup_projection_comparison]
  have he := congrArg (fun f => f (b ⊗ₜ[k] z))
    (relativeKronecker_projection_cup_cross_four k X P q n h u a)
  simp only [ConcreteCategory.comp_apply] at he
  change ((topPairProdLeft X P).singularKronecker (R := Rₖ) (M := Rₖ) k n
      (TauCeti.ChainComplex.cup k (relativeProductOppositeAlexanderWhitney k X P)
        (λ_ Rₖ).hom 4 q n (by omega) u a))
      (relativeModuleHomologyCross k X P q 4 n h (b ⊗ₜ[k] z)) =
    (X.singularKronecker (R := Rₖ) (M := Rₖ) k q a) b *
      (P.singularKronecker (R := Rₖ) (M := Rₖ) k 4 u) z
  simp only [TopPair.singularKronecker_def, TopCat.singularKronecker_def]
  exact he.trans (mul_comm _ _)

end Smoothability.RelativeProductAlexanderWhitney
