/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductHomology
public import Smoothability.Topology.RelativeProductFiber
public import Smoothability.Topology.ModuleCrossEvaluation
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.AlgebraicTopology.Singular.EilenbergZilber
import all TauCeti.AlgebraicTopology.Singular.EilenbergZilber
import all TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber

/-! # Relative product Alexander–Whitney and its original shuffle inverse. -/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

noncomputable section

namespace Smoothability.RelativeProductAlexanderWhitney

variable (k : Type) [CommRing k] (X : TopCat.{0}) (P : TopPair.{0})

local notation "Rₖ" => ModuleCat.of k k

private theorem singularChainMap_id :
    SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) Rₖ =
      𝟙 ((TopCat.toSSet.obj X).chainComplex Rₖ) := by
  change ((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj Rₖ).map
    (TopCat.toSSet.map (𝟙 X)) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

theorem relativeProductAlexanderWhitney_condition :
    SSet.chainComplexMap (TopCat.toSSet.map (topPairProdLeft X P).map) (Rₖ ⊗ Rₖ) ≫
      TopCat.alexanderWhitney X P.fst Rₖ Rₖ ≫
        (relativeProductChainSequence k X P).g = 0 := by
  have hn := TopCat.alexanderWhitney_naturality (𝟙 X) P.map Rₖ Rₖ
  rw [singularChainMap_id] at hn
  change SSet.chainComplexMap (TopCat.toSSet.map (topPairProdLeft X P).map) (Rₖ ⊗ Rₖ) ≫
      TopCat.alexanderWhitney X P.fst Rₖ Rₖ =
    TopCat.alexanderWhitney X P.snd Rₖ Rₖ ≫
      (relativeProductChainSequence k X P).f at hn
  erw [← Category.assoc, hn, Category.assoc,
    (relativeProductChainSequence k X P).zero, comp_zero]

@[expose] def relativeProductAlexanderWhitney :
    (topPairProdLeft X P).singularChainComplex (Rₖ ⊗ Rₖ) ⟶
      ((TopCat.toSSet.obj X).chainComplex Rₖ ⊗ P.singularChainComplex Rₖ) :=
  (CokernelCofork.IsColimit.desc'
    ((topPairProdLeft X P).isColimitCokernelCoforkSingularChainComplex (Rₖ ⊗ Rₖ))
    (TopCat.alexanderWhitney X P.fst Rₖ Rₖ ≫
      (relativeProductChainSequence k X P).g)
    (relativeProductAlexanderWhitney_condition k X P)).1

theorem quotient_relativeProductAlexanderWhitney :
    (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ) ≫
        relativeProductAlexanderWhitney k X P =
      TopCat.alexanderWhitney X P.fst Rₖ Rₖ ≫
        (relativeProductChainSequence k X P).g :=
  (CokernelCofork.IsColimit.desc'
    ((topPairProdLeft X P).isColimitCokernelCoforkSingularChainComplex (Rₖ ⊗ Rₖ)) _
    (relativeProductAlexanderWhitney_condition k X P)).2

theorem shuffleAlexanderWhitneyHomotopy_hom_naturality
    {X' Y Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') (i j : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map g) Rₖ).f i ≫
          (TopCat.shuffleAlexanderWhitneyHomotopy X' Y' Rₖ Rₖ).hom i j =
      (TopCat.shuffleAlexanderWhitneyHomotopy X Y Rₖ Rₖ).hom i j ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map g) Rₖ).f j := by
  simp only [TopCat.shuffleAlexanderWhitneyHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.zero_apply, zero_add]
  unfold SSet.shuffleAlexanderWhitneyHomotopy
  exact SSet.tensorChainComplexHomotopy_hom_naturality
    (C := ModuleCat.{0} k) (R := Rₖ) (S := Rₖ) (R' := Rₖ) (S' := Rₖ) _ _ _ _ _
    (TopCat.toSSet.map f) (TopCat.toSSet.map g) i j

theorem relativeShuffleAlexanderWhitneyHomotopy_condition (i j : ℕ) :
    (relativeProductChainSequence k X P).f.f i ≫
        (TopCat.shuffleAlexanderWhitneyHomotopy X P.fst Rₖ Rₖ).hom i j ≫
          (relativeProductChainSequence k X P).g.f j = 0 := by
  have hn := shuffleAlexanderWhitneyHomotopy_hom_naturality k X
    (𝟙 X) P.map i j
  rw [singularChainMap_id] at hn
  change (relativeProductChainSequence k X P).f.f i ≫
      (TopCat.shuffleAlexanderWhitneyHomotopy X P.fst Rₖ Rₖ).hom i j =
    (TopCat.shuffleAlexanderWhitneyHomotopy X P.snd Rₖ Rₖ).hom i j ≫
      (relativeProductChainSequence k X P).f.f j at hn
  erw [← Category.assoc, hn, Category.assoc, ← HomologicalComplex.comp_f,
    (relativeProductChainSequence k X P).zero, HomologicalComplex.zero_f, comp_zero]

@[expose] def relativeShuffleAlexanderWhitneyHomotopy :
    Homotopy (relativeShuffle k X P ≫ relativeProductAlexanderWhitney k X P) (𝟙 _) :=
  Homotopy.descCokernel (TopCat.shuffleAlexanderWhitneyHomotopy X P.fst Rₖ Rₖ)
    (relativeProductChainSequence k X P).f (relativeProductChainSequence k X P).g
    (relativeProductChainSequence k X P).g
    (fun n => by
      erw [← HomologicalComplex.comp_f, (relativeProductChainSequence k X P).zero,
        HomologicalComplex.zero_f])
    (fun n => ((HomologicalComplex.shortExact_iff_degreewise_shortExact
      (relativeProductChainSequence k X P)).mp
        (shortExact_relativeProductChainSequence k X P) n).gIsCokernel)
    (relativeShuffleAlexanderWhitneyHomotopy_condition k X P)
    (by
      erw [← Category.assoc, relativeProductChainSequence_g_relativeShuffle,
        Category.assoc, quotient_relativeProductAlexanderWhitney, ← Category.assoc])
    (by erw [Category.comp_id])

theorem relativeShuffle_comp_homologyMap_productAlexanderWhitney (n : ℕ) :
    homologyMap (relativeShuffle k X P) n ≫
        homologyMap (relativeProductAlexanderWhitney k X P) n = 𝟙 _ := by
  rw [← homologyMap_comp]
  exact ((relativeShuffleAlexanderWhitneyHomotopy k X P).homologyMap_eq n).trans
    (homologyMap_id _ n)

end Smoothability.RelativeProductAlexanderWhitney
