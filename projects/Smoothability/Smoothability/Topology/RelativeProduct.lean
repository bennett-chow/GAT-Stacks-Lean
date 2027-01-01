/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-! # The relative singular shuffle for a space times a pair

The actual product pair is `(X × P.fst, X × P.snd)` with the original product inclusion.
The ordinary singular shuffle descends through the original relative-chain cokernel. The
source sequence remains short exact after tensoring because the relative-chain sequence splits
in each degree. The two absolute Eilenberg--Zilber maps then imply that the descended shuffle
is a quasi-isomorphism. Its naturality uses the original maps of spaces and pairs.

This is the relative product comparison needed for the trivial-bundle calculation in the Thom
theorem. It holds over any commutative coefficient ring, before Künneth or field assumptions.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex
noncomputable section
namespace Smoothability

/-- The original product of a space with a topological pair, including its actual
subspace embedding. -/
@[expose] def topPairProdLeft (X : TopCat.{0}) (P : TopPair.{0}) : TopPair.{0} :=
  TopPair.of (𝟙 X ⊗ₘ P.map) (Topology.IsEmbedding.id.prodMap P.isEmbedding_map)

/-- The original product maps on ambient spaces and subspaces induce a map of product pairs. -/
@[expose] def topPairProdLeftMap {X Y : TopCat.{0}} {P Q : TopPair.{0}} (f : X ⟶ Y) (g : P ⟶ Q) :
    topPairProdLeft X P ⟶ topPairProdLeft Y Q :=
  TopPair.ofHom (f ⊗ₘ TopPair.Hom.fst g) (f ⊗ₘ TopPair.Hom.snd g) (by
    apply TopCat.ext
    rintro ⟨x, y⟩
    exact Prod.ext rfl (ConcreteCategory.congr_hom (TopPair.Hom.w g) y))

variable (k : Type) [CommRing k] (X : TopCat.{0}) (P : TopPair.{0})
local notation "Rₖ" => ModuleCat.of k k

/-- Tensor the original relative singular-chain sequence on the left with the chains of X. -/
abbrev relativeProductChainSequence : ShortComplex (ChainComplex (ModuleCat.{0} k) ℕ) :=
  tensorLeftShortComplex ((TopCat.toSSet.obj X).chainComplex Rₖ)
    (P.singularChainComplexShortComplex Rₖ)

/-- Tensoring preserves this original chain sequence because its first map splits in
every degree. -/
theorem shortExact_relativeProductChainSequence :
    (relativeProductChainSequence k X P).ShortExact :=
  shortExact_tensorLeftShortComplex ((TopCat.toSSet.obj X).chainComplex Rₖ)
    (P.shortExact_singularChainComplexShortComplex Rₖ)

private theorem singularChainMap_id :
    SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) Rₖ =
      𝟙 ((TopCat.toSSet.obj X).chainComplex Rₖ) := by
  change ((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj Rₖ).map
    (TopCat.toSSet.map (𝟙 X)) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- The ordinary singular shuffle commutes with the original product subspace inclusions. -/
theorem relativeShuffle_inclusion :
    (relativeProductChainSequence k X P).f ≫ TopCat.shuffle X P.fst Rₖ Rₖ =
      TopCat.shuffle X P.snd Rₖ Rₖ ≫
        SSet.chainComplexMap (TopCat.toSSet.map (topPairProdLeft X P).map) (Rₖ ⊗ Rₖ) := by
  have h := TopCat.shuffle_naturality (𝟙 X) P.map Rₖ Rₖ
  exact (congrArg (fun f =>
    (f ⊗ₘ SSet.chainComplexMap (TopCat.toSSet.map P.map) Rₖ) ≫
      TopCat.shuffle X P.fst Rₖ Rₖ) (singularChainMap_id k X)).symm.trans h

/-- The ordinary shuffle followed by the product quotient kills the original subspace chains. -/
theorem relativeShuffle_condition :
    (relativeProductChainSequence k X P).f ≫ TopCat.shuffle X P.fst Rₖ Rₖ ≫
      (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ) = 0 := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ))
      (relativeShuffle_inclusion k X P)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (TopCat.shuffle X P.snd Rₖ Rₖ ≫ ·)
          ((topPairProdLeft X P).chainComplexMap_comp_singularChainComplexπ (Rₖ ⊗ Rₖ))).trans
            comp_zero)))

/-- The original singular shuffle, descended to the quotient by the second-factor subspace. -/
@[expose] def relativeShuffle :
    ((TopCat.toSSet.obj X).chainComplex Rₖ ⊗ P.singularChainComplex Rₖ) ⟶
      (topPairProdLeft X P).singularChainComplex (Rₖ ⊗ Rₖ) :=
  (CokernelCofork.IsColimit.desc' (shortExact_relativeProductChainSequence k X P).gIsCokernel
    (TopCat.shuffle X P.fst Rₖ Rₖ ≫ (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ))
    (relativeShuffle_condition k X P)).1

/-- The descended shuffle retains the original absolute shuffle after the actual quotient maps. -/
theorem relativeProductChainSequence_g_relativeShuffle :
    (relativeProductChainSequence k X P).g ≫ relativeShuffle k X P =
      TopCat.shuffle X P.fst Rₖ Rₖ ≫ (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ) :=
  (CokernelCofork.IsColimit.desc' (shortExact_relativeProductChainSequence k X P).gIsCokernel
    (TopCat.shuffle X P.fst Rₖ Rₖ ≫ (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ))
    (relativeShuffle_condition k X P)).2

private def relativeShuffleSequenceMap : relativeProductChainSequence k X P ⟶
    (topPairProdLeft X P).singularChainComplexShortComplex (Rₖ ⊗ Rₖ) where
  τ₁ := TopCat.shuffle X P.snd Rₖ Rₖ
  τ₂ := TopCat.shuffle X P.fst Rₖ Rₖ
  τ₃ := relativeShuffle k X P
  comm₁₂ := (relativeShuffle_inclusion k X P).symm
  comm₂₃ := (relativeProductChainSequence_g_relativeShuffle k X P).symm

/-- The actual relative shuffle is a quasi-isomorphism over every commutative coefficient ring. -/
theorem quasiIso_relativeShuffle : QuasiIso (relativeShuffle k X P) := by
  have h₁ : QuasiIso (TopCat.shuffle X P.snd Rₖ Rₖ) := by
    rw [← TopCat.eilenbergZilberHomotopyEquiv_inv]
    infer_instance
  have h₂ : QuasiIso (TopCat.shuffle X P.fst Rₖ Rₖ) := by
    rw [← TopCat.eilenbergZilberHomotopyEquiv_inv]
    infer_instance
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (relativeShuffleSequenceMap k X P)
    (shortExact_relativeProductChainSequence k X P)
    ((topPairProdLeft X P).shortExact_singularChainComplexShortComplex (Rₖ ⊗ Rₖ)) h₁ h₂

/-- The relative shuffle commutes with the original maps of spaces and pairs. -/
theorem relativeShuffle_naturality {Y : TopCat.{0}} {Q : TopPair.{0}}
    (f : X ⟶ Y) (g : P ⟶ Q) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
        TopPair.singularChainComplexMap g Rₖ) ≫ relativeShuffle k Y Q =
      relativeShuffle k X P ≫
        TopPair.singularChainComplexMap (topPairProdLeftMap f g) (Rₖ ⊗ Rₖ) := by
  have hS := shortExact_relativeProductChainSequence k X P
  have := hS.epi_g
  apply (cancel_epi (relativeProductChainSequence k X P).g).mp
  change (𝟙 _ ⊗ₘ P.singularChainComplexπ Rₖ) ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
        TopPair.singularChainComplexMap g Rₖ) ≫ relativeShuffle k Y Q = _
  have hπ := TopPair.singularChainComplexπ_pair_naturality g Rₖ
  have ht : (𝟙 _ ⊗ₘ P.singularChainComplexπ Rₖ) ≫
        (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
          TopPair.singularChainComplexMap g Rₖ) =
      (SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
        SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst g)) Rₖ) ≫
          (𝟙 _ ⊗ₘ Q.singularChainComplexπ Rₖ) := by
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    exact congrArg (fun z => SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ z) hπ.symm
  let a := SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
    TopPair.singularChainComplexMap g Rₖ
  let b := SSet.chainComplexMap (TopCat.toSSet.map f) Rₖ ⊗ₘ
    SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst g)) Rₖ
  let s : ((TopCat.toSSet.obj X).chainComplex Rₖ ⊗
      (TopCat.toSSet.obj P.fst).chainComplex Rₖ) ⟶
      ((TopCat.toSSet.obj X).chainComplex Rₖ ⊗ P.singularChainComplex Rₖ) :=
    (relativeProductChainSequence k X P).g
  let t : ((TopCat.toSSet.obj Y).chainComplex Rₖ ⊗
      (TopCat.toSSet.obj Q.fst).chainComplex Rₖ) ⟶
      ((TopCat.toSSet.obj Y).chainComplex Rₖ ⊗ Q.singularChainComplex Rₖ) :=
    (relativeProductChainSequence k Y Q).g
  let πP := (topPairProdLeft X P).singularChainComplexπ (Rₖ ⊗ Rₖ)
  let πQ := (topPairProdLeft Y Q).singularChainComplexπ (Rₖ ⊗ Rₖ)
  let cg := SSet.chainComplexMap
    (TopCat.toSSet.map (TopPair.Hom.fst (topPairProdLeftMap f g))) (Rₖ ⊗ Rₖ)
  let rg := TopPair.singularChainComplexMap (topPairProdLeftMap f g) (Rₖ ⊗ Rₖ)
  have hshuffle := TopCat.shuffle_naturality f (TopPair.Hom.fst g) Rₖ Rₖ
  have htarget := TopPair.singularChainComplexπ_pair_naturality
    (topPairProdLeftMap f g) (Rₖ ⊗ Rₖ)
  calc
    s ≫ a ≫ relativeShuffle k Y Q = (s ≫ a) ≫ relativeShuffle k Y Q :=
      (Category.assoc _ _ _).symm
    _ = (b ≫ t) ≫ relativeShuffle k Y Q := congrArg (· ≫ relativeShuffle k Y Q) ht
    _ = b ≫ (t ≫ relativeShuffle k Y Q) := Category.assoc _ _ _
    _ = b ≫ (TopCat.shuffle Y Q.fst Rₖ Rₖ ≫ πQ) :=
      congrArg (b ≫ ·) (relativeProductChainSequence_g_relativeShuffle k Y Q)
    _ = (b ≫ TopCat.shuffle Y Q.fst Rₖ Rₖ) ≫ πQ := (Category.assoc _ _ _).symm
    _ = (TopCat.shuffle X P.fst Rₖ Rₖ ≫ cg) ≫ πQ := congrArg (· ≫ πQ) hshuffle
    _ = TopCat.shuffle X P.fst Rₖ Rₖ ≫ (cg ≫ πQ) := Category.assoc _ _ _
    _ = TopCat.shuffle X P.fst Rₖ Rₖ ≫ (πP ≫ rg) :=
      congrArg (TopCat.shuffle X P.fst Rₖ Rₖ ≫ ·) htarget
    _ = (TopCat.shuffle X P.fst Rₖ Rₖ ≫ πP) ≫ rg := (Category.assoc _ _ _).symm
    _ = (s ≫ relativeShuffle k X P) ≫ rg :=
      congrArg (· ≫ rg) (relativeProductChainSequence_g_relativeShuffle k X P).symm
    _ = s ≫ (relativeShuffle k X P ≫ rg) := Category.assoc _ _ _

end Smoothability
