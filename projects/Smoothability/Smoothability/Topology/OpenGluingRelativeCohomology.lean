/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluing
public import Smoothability.Topology.RelativeCohomologyOpenCover

/-! # Relative cohomology gluing through the original two chart maps -/

public section
noncomputable section

open CategoryTheory Limits Topology TopologicalSpace Set

namespace Smoothability.OpenGluing

universe w
variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Opens X} {V : Opens Y} (e : U ≃ₜ V) (A : Set (OpenGluing e))

/-- Restriction of a pair to the original first chart. -/
abbrev leftChartPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of X) (left e ⁻¹' A)

/-- Restriction of a pair to the original second chart. -/
abbrev rightChartPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of Y) (right e ⁻¹' A)

/-- Restriction of a pair to the original overlap. -/
abbrev overlapChartPair : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of U) {z | left e z ∈ A}

/-- The original first chart as a map of pairs. -/
abbrev leftChartPairMap : leftChartPair e A ⟶ TopPair.ofSubset A :=
  TopPair.ofSubsetMap (TopCat.ofHom (left e)) fun _ h => h

/-- The original second chart as a map of pairs. -/
abbrev rightChartPairMap : rightChartPair e A ⟶ TopPair.ofSubset A :=
  TopPair.ofSubsetMap (TopCat.ofHom (right e)) fun _ h => h

/-- Inclusion of the original overlap into the first chart. -/
abbrev overlapLeftChartPairMap : overlapChartPair e A ⟶ leftChartPair e A :=
  TopPair.ofSubsetMap (B := {z : U | left e z ∈ A}) (B' := left e ⁻¹' A)
    (TopCat.ofHom (ContinuousMap.subtypeVal (U : Set X))) fun _ h => h

/-- The actual transition from the original overlap into the second chart. -/
abbrev overlapRightChartPairMap : overlapChartPair e A ⟶ rightChartPair e A :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ((ContinuousMap.subtypeVal V).comp (ContinuousMap.ofClass e)))
    (by
      intro z h
      change right e (e z) ∈ A
      rw [← left_overlap]
      exact h)

/-- Identification of the first chart pair with the pair over its open image. -/
@[expose] def leftChartPairIso :
    leftChartPair e A ≅ TopPair.interPair (range (left e)) A :=
  TopPair.ofSubsetIso (leftHomeomorph e) fun _ => Iff.rfl

/-- Identification of the second chart pair with the pair over its open image. -/
@[expose] def rightChartPairIso :
    rightChartPair e A ≅ TopPair.interPair (range (right e)) A :=
  TopPair.ofSubsetIso (rightHomeomorph e) fun _ => Iff.rfl

/-- Identification of the original overlap pair with the intersection of the two images. -/
@[expose] def overlapChartPairIso : overlapChartPair e A ≅
    TopPair.interPair (range (left e) ∩ range (right e)) A :=
  TopPair.ofSubsetIso (overlapHomeomorph e) (by
    intro z
    change left e z ∈ A ↔ (overlapHomeomorph e z : OpenGluing e) ∈ A
    rw [coe_overlapHomeomorph])

/-- The first chart identification preserves its original map into the whole space. -/
theorem leftChartPairIso_comp :
    (leftChartPairIso e A).hom ≫ TopPair.excisionMap (range (left e)) A =
      leftChartPairMap e A := by
  apply TopPair.hom_ext_of_fst
  ext x
  change TopPair.Hom.fst (TopPair.excisionMap (range (left e)) A)
    (TopPair.Hom.fst (leftChartPairIso e A).hom x) = _
  erw [TopPair.excisionMap_fst_apply, leftChartPairIso, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply]
  exact (coe_leftHomeomorph e x).trans (TopPair.ofSubsetMap_fst_apply _ _ x).symm

/-- The second chart identification preserves its original map into the whole space. -/
theorem rightChartPairIso_comp :
    (rightChartPairIso e A).hom ≫ TopPair.excisionMap (range (right e)) A =
      rightChartPairMap e A := by
  apply TopPair.hom_ext_of_fst
  ext y
  change TopPair.Hom.fst (TopPair.excisionMap (range (right e)) A)
    (TopPair.Hom.fst (rightChartPairIso e A).hom y) = _
  erw [TopPair.excisionMap_fst_apply, rightChartPairIso, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply]
  exact (coe_rightHomeomorph e y).trans (TopPair.ofSubsetMap_fst_apply _ _ y).symm

/-- The overlap identification preserves its original first chart inclusion. -/
theorem overlapChartPairIso_left :
    (overlapChartPairIso e A).hom ≫ interPairInclusion A inter_subset_left =
      overlapLeftChartPairMap e A ≫ (leftChartPairIso e A).hom := by
  apply TopPair.hom_ext_of_fst
  ext z
  apply Subtype.ext
  change (TopPair.Hom.fst (interPairInclusion A
      (inter_subset_left : range (left e) ∩ range (right e) ⊆ range (left e)))
    (TopPair.Hom.fst (overlapChartPairIso e A).hom z) : range (left e)).val = _
  erw [TopPair.interPairMap_fst_apply, overlapChartPairIso, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply]
  change (overlapHomeomorph e z : OpenGluing e) =
    (TopPair.Hom.fst (leftChartPairIso e A).hom
      (TopPair.Hom.fst (overlapLeftChartPairMap e A) z) : range (left e)).val
  erw [leftChartPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
    overlapLeftChartPairMap, TopPair.ofSubsetMap_fst_apply]
  exact coe_overlapHomeomorph e z

/-- The overlap identification preserves the original transition to the second chart. -/
theorem overlapChartPairIso_right :
    (overlapChartPairIso e A).hom ≫ interPairInclusion A inter_subset_right =
      overlapRightChartPairMap e A ≫ (rightChartPairIso e A).hom := by
  apply TopPair.hom_ext_of_fst
  ext z
  apply Subtype.ext
  change (TopPair.Hom.fst (interPairInclusion A
      (inter_subset_right : range (left e) ∩ range (right e) ⊆ range (right e)))
    (TopPair.Hom.fst (overlapChartPairIso e A).hom z) : range (right e)).val = _
  erw [TopPair.interPairMap_fst_apply, overlapChartPairIso, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply]
  change (overlapHomeomorph e z : OpenGluing e) =
    (TopPair.Hom.fst (rightChartPairIso e A).hom
      (TopPair.Hom.fst (overlapRightChartPairMap e A) z) : range (right e)).val
  erw [rightChartPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
    overlapRightChartPairMap, TopPair.ofSubsetMap_fst_apply]
  exact (coe_overlapHomeomorph e z).trans (left_overlap e z)

variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]

/-- Compatible relative cohomology classes on the two original charts extend to the glued pair. -/
theorem relativeCohomology_glue (n : ℕ)
    (aX : (leftChartPair e A).singularCohomology R k M n)
    (aY : (rightChartPair e A).singularCohomology R k M n)
    (h : TopPair.singularCohomologyMap (overlapLeftChartPairMap e A) n aX =
      TopPair.singularCohomologyMap (overlapRightChartPairMap e A) n aY) :
    ∃ a : (TopPair.ofSubset A).singularCohomology R k M n,
      TopPair.singularCohomologyMap (leftChartPairMap e A) n a = aX ∧
      TopPair.singularCohomologyMap (rightChartPairMap e A) n a = aY := by
  let eX := (asIso (TopPair.singularCohomologyMap
    (R := R) (k := k) (M := M) (leftChartPairIso e A).hom n)).toLinearEquiv
  let eY := (asIso (TopPair.singularCohomologyMap
    (R := R) (k := k) (M := M) (rightChartPairIso e A).hom n)).toLinearEquiv
  have hover : TopPair.singularCohomologyMap (interPairInclusion A inter_subset_left) n
      (eX.symm aX) = TopPair.singularCohomologyMap
        (interPairInclusion A inter_subset_right) n (eY.symm aY) := by
    apply (asIso (TopPair.singularCohomologyMap
      (R := R) (k := k) (M := M) (overlapChartPairIso e A).hom n)).toLinearEquiv.injective
    change TopPair.singularCohomologyMap (overlapChartPairIso e A).hom n
        (TopPair.singularCohomologyMap _ n (eX.symm aX)) =
      TopPair.singularCohomologyMap (overlapChartPairIso e A).hom n
        (TopPair.singularCohomologyMap _ n (eY.symm aY))
    conv_lhs =>
      erw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
        overlapChartPairIso_left, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    conv_rhs =>
      erw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
        overlapChartPairIso_right, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    change TopPair.singularCohomologyMap _ n (eX (eX.symm aX)) =
      TopPair.singularCohomologyMap _ n (eY (eY.symm aY))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact h
  obtain ⟨a, haX, haY⟩ := relativeCohomology_glue_openCover A (range (left e)) R M
    (range (right e)) (isOpenEmbedding_left e).isOpen_range
    (isOpenEmbedding_right e).isOpen_range (range_left_union_range_right e) n
    (eX.symm aX) (eY.symm aY) hover
  refine ⟨a, ?_, ?_⟩
  · rw [← leftChartPairIso_comp, TopPair.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, haX]
    exact eX.apply_symm_apply aX
  · rw [← rightChartPairIso_comp, TopPair.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, haY]
    exact eY.apply_symm_apply aY

end Smoothability.OpenGluing
