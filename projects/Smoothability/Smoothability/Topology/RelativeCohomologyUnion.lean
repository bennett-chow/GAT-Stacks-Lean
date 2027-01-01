/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyOpenCover

/-! # Relative cohomology gluing over unions, with original restriction maps

Compatible relative classes on two open subsets glue on their union. The proof applies the
existing original open-cover gluing theorem inside the union, using explicit homeomorphisms
that flatten the nested subspaces and commute with the original inclusion maps.
-/

public section

open CategoryTheory Limits Topology
noncomputable section
universe w

namespace Smoothability
variable {X : TopCat.{w}} (A : Set X) {U V W : Set X}

/-- An original restriction inclusion retains the original ambient point. -/
theorem interPairInclusion_fst_val (h : U ⊆ V) (p : U) :
    (TopPair.Hom.fst (interPairInclusion A h) p).val = p.val :=
  TopPair.interPairMap_fst_apply (𝟙 X) h (Set.mapsTo_id A) p

/-- Restriction to the whole ambient space is an isomorphism of the original pairs. -/
theorem isIso_excisionMap_univ : IsIso (TopPair.excisionMap Set.univ A) := by
  let e := TopCat.isoOfHomeo (X := TopCat.of (Set.univ : Set X)) (Y := X)
    (Homeomorph.Set.univ X)
  have he : TopPair.Hom.fst (TopPair.excisionMap Set.univ A) = e.hom := by
    apply TopCat.ext
    intro p
    exact TopPair.excisionMap_fst_apply _ _ p
  have : IsIso (TopPair.Hom.fst (TopPair.excisionMap Set.univ A)) := by
    rw [he]
    exact e.isIso_hom
  apply TopPair.isIso_of_isIso_fst_of_surjective_snd
  intro v
  refine ⟨⟨⟨v.val, trivial⟩, v.property⟩, ?_⟩
  exact Subtype.ext (TopPair.excisionMap_snd_apply (X := X) Set.univ A _)

/-- Flatten a restriction of an ambient subset to a smaller original subset. -/
def nestedSubsetHomeomorph (h : U ⊆ V) :
    (Subtype.val ⁻¹' U : Set V) ≃ₜ U where
  toFun p := ⟨p.val.val, p.property⟩
  invFun u := ⟨⟨u.val, h u.property⟩, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The nested relative pair is the original restriction pair on the smaller subset. -/
def interPairNestedIso (h : U ⊆ V) :
    TopPair.interPair (X := TopCat.of V) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' A) ≅
      TopPair.interPair U A :=
  TopPair.ofSubsetIso (nestedSubsetHomeomorph h) (fun _ => Iff.rfl)

/-- The flattening pair isomorphism retains the original point. -/
theorem interPairNestedIso_hom_fst_apply (h : U ⊆ V) (p : (Subtype.val ⁻¹' U : Set V)) :
    (TopPair.Hom.fst (interPairNestedIso A h).hom p).val = p.val.val := by
  unfold interPairNestedIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- Nested restriction followed by flattening is the original restriction inclusion. -/
theorem interPairNestedIso_hom_comp_inclusion (h : U ⊆ V) :
    (interPairNestedIso A h).hom ≫ interPairInclusion A h =
      TopPair.excisionMap (X := TopCat.of V) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' A) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  apply Subtype.ext
  change (TopPair.Hom.fst (interPairInclusion A h)
    (TopPair.Hom.fst (interPairNestedIso A h).hom p)).val = _
  exact (interPairInclusion_fst_val A h _).trans
    ((interPairNestedIso_hom_fst_apply A h p).trans
      (congrArg Subtype.val (TopPair.excisionMap_fst_apply (X := TopCat.of V)
        (Subtype.val ⁻¹' U : Set V) (Subtype.val ⁻¹' A) p)).symm)


/-- Flattening commutes with inclusions between two subsets of the same ambient subset. -/
theorem interPairNestedIso_naturality (hUV : U ⊆ V) (hVW : V ⊆ W) :
    interPairInclusion (X := TopCat.of W) (Subtype.val ⁻¹' A) (Set.preimage_mono hUV) ≫
        (interPairNestedIso A hVW).hom =
      (interPairNestedIso A (hUV.trans hVW)).hom ≫ interPairInclusion A hUV := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  apply Subtype.ext
  change (TopPair.Hom.fst (interPairNestedIso A hVW).hom
    (TopPair.Hom.fst (interPairInclusion (X := TopCat.of W) (Subtype.val ⁻¹' A)
      (Set.preimage_mono hUV)) p)).val = _
  have hi := congrArg Subtype.val (interPairInclusion_fst_val
    (X := TopCat.of W) (Subtype.val ⁻¹' A) (Set.preimage_mono hUV) p)
  exact (interPairNestedIso_hom_fst_apply A hVW _).trans
    (hi.trans ((interPairInclusion_fst_val A hUV _).trans
      (interPairNestedIso_hom_fst_apply A (hUV.trans hVW) p)).symm)


/-- Compatible original relative classes on two open subsets extend over their union. -/
theorem relativeCohomology_glue_union {K : Type w} [CommRing K]
    (R M : ModuleCat.{w} K) [Module.Projective K R] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (aU : (TopPair.interPair U A).singularCohomology R K M n)
    (aV : (TopPair.interPair V A).singularCohomology R K M n)
    (hUV : TopPair.singularCohomologyMap (interPairInclusion A Set.inter_subset_left) n aU =
      TopPair.singularCohomologyMap (interPairInclusion A Set.inter_subset_right) n aV) :
    ∃ a : (TopPair.interPair (U ∪ V) A).singularCohomology R K M n,
      TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_left) n a = aU ∧
      TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_right) n a = aV := by
  let Y := TopCat.of ↥(U ∪ V)
  let A' : Set Y := Subtype.val ⁻¹' A
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  let eU := interPairNestedIso A (Set.subset_union_left : U ⊆ U ∪ V)
  let eV := interPairNestedIso A (Set.subset_union_right : V ⊆ U ∪ V)
  let u := TopPair.singularCohomologyMap eU.hom n aU
  let v := TopPair.singularCohomologyMap eV.hom n aV
  have hc : U' ∪ V' = Set.univ := by
    ext p
    exact iff_true_intro p.property
  have huv : TopPair.singularCohomologyMap (interPairInclusion A' Set.inter_subset_left) n u =
      TopPair.singularCohomologyMap (interPairInclusion A' Set.inter_subset_right) n v := by
    change TopPair.singularCohomologyMap
        (interPairInclusion (X := Y) A' (Set.preimage_mono Set.inter_subset_left)) n
        (TopPair.singularCohomologyMap eU.hom n aU) =
      TopPair.singularCohomologyMap
        (interPairInclusion (X := Y) A' (Set.preimage_mono Set.inter_subset_right)) n
        (TopPair.singularCohomologyMap eV.hom n aV)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
    rw [interPairNestedIso_naturality A (Set.inter_subset_left : U ∩ V ⊆ U)
        (Set.subset_union_left : U ⊆ U ∪ V),
      interPairNestedIso_naturality A (Set.inter_subset_right : U ∩ V ⊆ V)
        (Set.subset_union_right : V ⊆ U ∪ V),
      TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hUV]
  obtain ⟨a, haU, haV⟩ := relativeCohomology_glue_openCover A' U' R M V'
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) hc n u v huv
  refine ⟨a, ?_, ?_⟩
  · let c := ((TopPair.singularCohomologyFunctor R K M n).mapIso eU.op).toLinearEquiv
    apply c.injective
    change TopPair.singularCohomologyMap eU.hom n
        (TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_left) n a) = u
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      interPairNestedIso_hom_comp_inclusion]
    exact haU
  · let c := ((TopPair.singularCohomologyFunctor R K M n).mapIso eV.op).toLinearEquiv
    apply c.injective
    change TopPair.singularCohomologyMap eV.hom n
        (TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_right) n a) = v
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      interPairNestedIso_hom_comp_inclusion]
    exact haV

end Smoothability
