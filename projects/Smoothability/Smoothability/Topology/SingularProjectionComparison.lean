/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ThomProjectionMayerVietoris
public import Smoothability.Topology.SimplicialProjectionCup
import all TauCeti.AlgebraicTopology.Cohomology.Basic
public import Smoothability.Topology.RelativeCohomologyOpenCover

/-! # Original singular restrictions and actual range/preimage comparisons

All projection and inclusion squares are proved for the original topological maps.
The union square uses small singular simplices, not a full-singular pushout.
-/

public section
noncomputable section

section

open CategoryTheory

namespace Smoothability

/-- The original restricted ambient map agrees with the map on singular preimages,
through the original relative range comparison and the base range factorization. -/
theorem singularInterPairRangeMap_comp_restrictPreimage
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B) (U : Set B) :
    let i : TopCat.of U ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal U)
    let T := SSet.Subcomplex.range (TopCat.toSSet.map i)
    (singularInterPairRangeMap A (p ⁻¹' U)).right ≫
      SSet.Subcomplex.homOfLE
        (ThomProjectionMayerVietoris.singularInterPairSubcomplex_preimage A p U).le ≫
      T.fromPreimage (TopCat.toSSet.map p) =
    TopCat.toSSet.map (TopCat.ofHom (p.hom.restrictPreimage U)) ≫
      SSet.Subcomplex.toRange (TopCat.toSSet.map i) := by
  dsimp only
  have htop :
      TopPair.Hom.fst (TopPair.excisionMap (p ⁻¹' U) A) ≫ p =
        TopCat.ofHom (p.hom.restrictPreimage U) ≫
          TopCat.ofHom (ContinuousMap.subtypeVal U) := by
    apply TopCat.ext
    intro x
    change p (TopPair.Hom.fst (TopPair.excisionMap (p ⁻¹' U) A) x) = p x.val
    rw [TopPair.excisionMap_fst_apply]
  have hsing :
      TopCat.toSSet.map (TopPair.Hom.fst (TopPair.excisionMap (p ⁻¹' U) A)) ≫
        TopCat.toSSet.map p =
      TopCat.toSSet.map (TopCat.ofHom (p.hom.restrictPreimage U)) ≫
        TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) := by
    have hh := congrArg TopCat.toSSet.map htop
    erw [Functor.map_comp, Functor.map_comp] at hh
    exact hh
  have hrange :
      (singularInterPairRangeMap A (p ⁻¹' U)).right ≫
        (singularInterPairSubcomplex A (p ⁻¹' U)).ι =
      TopCat.toSSet.map (TopPair.Hom.fst (TopPair.excisionMap (p ⁻¹' U) A)) := by
    change SSet.Subcomplex.toRange _ ≫ _ = _
    exact SSet.Subcomplex.toRange_ι _
  apply (cancel_mono
    (SSet.Subcomplex.range
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))).ι).mp
  erw [Category.assoc, Category.assoc, SSet.Subcomplex.fromPreimage_ι,
    SSet.Subcomplex.homOfLE_ι_assoc, Category.assoc, SSet.Subcomplex.toRange_ι]
  erw [← Category.assoc, hrange]
  exact hsing

end Smoothability

end

section

open CategoryTheory

namespace Smoothability

/-- Restricting to the same ambient subcomplex is the identity map of pairs. -/
@[simp] theorem simplicialPairRestrictionMap_refl (P : SSetPair.{0})
    (S : P.right.Subcomplex) :
    simplicialPairRestrictionMap P (le_refl S) = 𝟙 (P.restrict S) := by
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

/-- Equality of ambient subcomplexes makes their original restriction inclusion invertible. -/
theorem isIso_simplicialPairRestrictionMap_of_eq (P : SSetPair.{0})
    {S T : P.right.Subcomplex} (h : S = T) :
    IsIso (simplicialPairRestrictionMap P h.le) := by
  subst T
  rw [simplicialPairRestrictionMap_refl]
  infer_instance

/-- The singular pair of the original preimage restriction maps to the simplicial preimage. -/
@[expose] def singularInterPairPreimageMap
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B) (U : Set B) :
    TopPair.toSSetPair.obj (TopPair.interPair (p ⁻¹' U) A) ⟶
      (TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrict
        ((SSet.Subcomplex.range
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))).preimage
            (TopCat.toSSet.map p)) :=
  singularInterPairRangeMap A (p ⁻¹' U) ≫
    simplicialPairRestrictionMap (TopPair.toSSetPair.obj (TopPair.ofSubset A))
      (ThomProjectionMayerVietoris.singularInterPairSubcomplex_preimage A p U).le

instance singularInterPairPreimageMap_isIso
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B) (U : Set B) :
    IsIso (singularInterPairPreimageMap A p U) := by
  have he := isIso_simplicialPairRestrictionMap_of_eq
    (TopPair.toSSetPair.obj (TopPair.ofSubset A))
    (ThomProjectionMayerVietoris.singularInterPairSubcomplex_preimage A p U)
  unfold singularInterPairPreimageMap
  exact @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _
    (singularInterPairRangeMap_isIso A (p ⁻¹' U)) he

/-- The preimage comparison retains the original ambient projection. -/
theorem singularInterPairPreimageMap_comp_projection
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B) (U : Set B) :
    let i : TopCat.of U ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal U)
    let T := SSet.Subcomplex.range (TopCat.toSSet.map i)
    (singularInterPairPreimageMap A p U).right ≫ T.fromPreimage (TopCat.toSSet.map p) =
      TopCat.toSSet.map (TopCat.ofHom (p.hom.restrictPreimage U)) ≫
        SSet.Subcomplex.toRange (TopCat.toSSet.map i) := by
  dsimp only
  have hh := singularInterPairRangeMap_comp_restrictPreimage
    A p U
  dsimp only at hh
  change ((singularInterPairRangeMap A (p ⁻¹' U)).right ≫
    SSet.Subcomplex.homOfLE
      (ThomProjectionMayerVietoris.singularInterPairSubcomplex_preimage A p U).le) ≫ _ = _
  erw [Category.assoc]
  exact hh

/-- The preimage comparison followed by inclusion is the original topological restriction. -/
theorem singularInterPairPreimageMap_comp_restrictι
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B) (U : Set B) :
    singularInterPairPreimageMap A p U ≫
      (TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrictι
        ((SSet.Subcomplex.range
          (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))).preimage
            (TopCat.toSSet.map p)) =
      TopPair.toSSetPair.map (TopPair.excisionMap (p ⁻¹' U) A) := by
  unfold singularInterPairPreimageMap
  erw [Category.assoc, simplicialPairRestrictionMap_comp]
  exact simplicialPairRangeMap_comp _

end Smoothability

end

section

open CategoryTheory

namespace TopCat

/-- The singular ranges of two subsets and their intersection form the actual
small-singular union square. No full-singular pushout is asserted. -/
theorem singularRange_bicart {X : TopCat.{0}} (U V : Set X) :
    SSet.Subcomplex.BicartSq
      (SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))))
      (SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal U))))
      (SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal V))))
      (X.smallSingularSubcomplex ![U, V]) := by
  constructor
  · ext n σ
    change (σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal U)))).obj n ∨
      σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal V)))).obj n) ↔ _
    erw [TopCat.mem_range_toSSet_subtypeVal_iff, TopCat.mem_range_toSSet_subtypeVal_iff,
      TopCat.mem_smallSingularSubcomplex_iff]
    simp only [Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ext n σ
    change (σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal U)))).obj n ∧
      σ ∈ (SSet.Subcomplex.range (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal V)))).obj n) ↔ _
    erw [TopCat.mem_range_toSSet_subtypeVal_iff, TopCat.mem_range_toSSet_subtypeVal_iff,
      TopCat.mem_range_toSSet_subtypeVal_iff]
    exact Set.subset_inter_iff.symm

end TopCat

end
