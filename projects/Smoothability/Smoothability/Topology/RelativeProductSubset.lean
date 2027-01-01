/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.RelativeProductFiber
public import TauCeti.Topology.Category.TopPair
/-! # Product pairs as the original subsets of product spaces. -/
public section
open CategoryTheory
noncomputable section
namespace Smoothability
variable (X Y Z : TopCat.{0}) (A : Set Y)

/-- The natural map from a product pair to the corresponding actual subset pair. -/
@[expose] def topPairProdLeftSubsetMap :
    topPairProdLeft X (TopPair.ofSubset A) ⟶
      TopPair.ofSubset (X := TopCat.of (X × Y)) (Prod.snd ⁻¹' A) :=
  TopPair.ofHom (𝟙 (TopCat.of (X × Y)))
    (TopCat.ofHom ⟨fun p => ⟨(p.1, p.2.val), p.2.property⟩, by fun_prop⟩) (by
      apply TopCat.ext
      intro p
      rfl)

theorem isIso_topPairProdLeftSubsetMap : IsIso (topPairProdLeftSubsetMap X Y A) := by
  have : IsIso (TopPair.Hom.fst (topPairProdLeftSubsetMap X Y A)) :=
    by change IsIso (𝟙 (TopCat.of (X × Y))); infer_instance
  apply TopPair.isIso_of_isIso_fst_of_surjective_snd
  intro p
  exact ⟨(p.val.1, ⟨p.val.2, p.property⟩), rfl⟩

/-- The original product and subset descriptions are isomorphic as topological pairs. -/
@[expose] def topPairProdLeftSubsetIso :
    topPairProdLeft X (TopPair.ofSubset A) ≅
      TopPair.ofSubset (X := TopCat.of (X × Y)) (Prod.snd ⁻¹' A) := by
  have := isIso_topPairProdLeftSubsetMap X Y A
  exact asIso (topPairProdLeftSubsetMap X Y A)

/-- The product-pair identification retains every ambient point. -/
theorem topPairProdLeftSubsetIso_hom_fst_apply (p : X × Y) :
    TopPair.Hom.fst (topPairProdLeftSubsetIso X Y A).hom p = p := rfl

variable (B : Set Z)
/-- The nested product pair has its usual subset of the triple product as subspace. -/
@[expose] def topPairProdLeftNestedSubsetMap :
    topPairProdLeft X (topPairProdLeft Y (TopPair.ofSubset B)) ⟶
      TopPair.ofSubset (X := TopCat.of (X × (Y × Z))) {p | p.2.2 ∈ B} :=
  TopPair.ofHom (𝟙 (TopCat.of (X × (Y × Z))))
    (TopCat.ofHom ⟨fun p : X × (Y × B) => ⟨(p.1, (p.2.1, p.2.2.val)), p.2.2.property⟩,
      by fun_prop⟩) (by
        apply TopCat.ext
        intro p
        rfl)

theorem isIso_topPairProdLeftNestedSubsetMap :
    IsIso (topPairProdLeftNestedSubsetMap X Y Z B) := by
  have : IsIso (TopPair.Hom.fst (topPairProdLeftNestedSubsetMap X Y Z B)) :=
    by change IsIso (𝟙 (TopCat.of (X × (Y × Z)))); infer_instance
  apply TopPair.isIso_of_isIso_fst_of_surjective_snd
  intro p
  exact ⟨(p.val.1, (p.val.2.1, ⟨p.val.2.2, p.property⟩)), rfl⟩

/-- The nested product pair identifies with its actual product subset pair. -/
@[expose] def topPairProdLeftNestedSubsetIso :
    topPairProdLeft X (topPairProdLeft Y (TopPair.ofSubset B)) ≅
      TopPair.ofSubset (X := TopCat.of (X × (Y × Z))) {p | p.2.2 ∈ B} := by
  have := isIso_topPairProdLeftNestedSubsetMap X Y Z B
  exact asIso (topPairProdLeftNestedSubsetMap X Y Z B)

theorem topPairProdLeftNestedSubsetIso_hom_fst_apply (p : X × (Y × Z)) :
    TopPair.Hom.fst (topPairProdLeftNestedSubsetIso X Y Z B).hom p = p := rfl

/-- Projection between the actual nested product subset pairs. -/
@[expose] def topPairNestedSubsetSnd :
    TopPair.ofSubset (X := TopCat.of (X × (Y × Z))) {p | p.2.2 ∈ B} ⟶
      TopPair.ofSubset (X := TopCat.of (Y × Z)) (Prod.snd ⁻¹' B) :=
  TopPair.ofSubsetMap (TopCat.ofHom ContinuousMap.snd) (fun _ hp => hp)

/-- The subset identifications commute with the original product projection. -/
theorem topPairProdLeftNestedSubsetIso_comp_snd :
    (topPairProdLeftNestedSubsetIso X Y Z B).hom ≫ topPairNestedSubsetSnd X Y Z B =
      topPairProdLeftSnd X (topPairProdLeft Y (TopPair.ofSubset B)) ≫
        (topPairProdLeftSubsetIso Y Z B).hom := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  change TopPair.Hom.fst (topPairNestedSubsetSnd X Y Z B)
      (TopPair.Hom.fst (topPairProdLeftNestedSubsetIso X Y Z B).hom p) =
    TopPair.Hom.fst (topPairProdLeftSubsetIso Y Z B).hom p.2
  erw [topPairProdLeftNestedSubsetIso_hom_fst_apply,
    topPairProdLeftSubsetIso_hom_fst_apply]
  exact TopPair.ofSubsetMap_fst_apply _ _ p
end Smoothability
