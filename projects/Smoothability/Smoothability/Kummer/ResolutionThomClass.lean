/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ResolutionMap
public import Smoothability.Kummer.ResolutionThomTransition
public import Smoothability.Topology.OpenGluingRelativeCohomology

/-! # An integral Thom class on the actual exceptional resolution

The class restricts to the normalized complex local Thom class in every original fibre chart.
It is constructed by relative cohomology gluing along the original square transition.
-/

public section
noncomputable section

open CategoryTheory Topology

namespace Smoothability.Kummer

local instance resolutionThomClassLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- The complement of the exceptional zero section in the full original resolution. -/
@[expose] def resolutionThomComplement : Set Resolution :=
  {x | resolutionMap x ≠ coneVertex}

/-- The actual resolution relative to the complement of its exceptional zero section. -/
abbrev resolutionThomPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of Resolution) resolutionThomComplement

/-- In the first chart, the exceptional zero section is exactly the zero fibre coordinate. -/
theorem resolutionMapLeft_eq_vertex (z : ℂ × ℂ) :
    resolutionMapLeft z = coneVertex ↔ z.1 = 0 := by
  constructor
  · exact fun h => congrArg (fun q : QuadricCone => q.val.1) h
  · intro h
    apply Subtype.ext
    simp [resolutionMapLeft, coneVertex, h]

/-- In the second chart, the exceptional zero section is exactly the zero fibre coordinate. -/
theorem resolutionMapRight_eq_vertex (z : ℂ × ℂ) :
    resolutionMapRight z = coneVertex ↔ z.1 = 0 := by
  constructor
  · exact fun h => congrArg (fun q : QuadricCone => q.val.2.2) h
  · intro h
    apply Subtype.ext
    simp [resolutionMapRight, coneVertex, h]

/-- The first original chart's punctured fibres are precisely the preimage of the complement. -/
theorem resolutionThomComplement_left (z : ℂ × ℂ) :
    OpenGluing.left resolutionTransition z ∈ resolutionThomComplement ↔ z.1 ≠ 0 := by
  change resolutionMap (OpenGluing.left resolutionTransition z) ≠ coneVertex ↔ _
  rw [resolutionMap_left]
  exact not_congr (resolutionMapLeft_eq_vertex z)

/-- The second original chart's punctured fibres are precisely the preimage of the complement. -/
theorem resolutionThomComplement_right (z : ℂ × ℂ) :
    OpenGluing.right resolutionTransition z ∈ resolutionThomComplement ↔ z.1 ≠ 0 := by
  change resolutionMap (OpenGluing.right resolutionTransition z) ≠ coneVertex ↔ _
  rw [resolutionMap_right]
  exact not_congr (resolutionMapRight_eq_vertex z)

/-- The first original chart is a map from its actual punctured-fibre pair. -/
@[expose] def resolutionLeftThomPairMap : resolutionChartThomPair ⟶ resolutionThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (OpenGluing.left resolutionTransition))
    fun z h => (resolutionThomComplement_left z).mpr h

/-- The second original chart is a map from its actual punctured-fibre pair. -/
@[expose] def resolutionRightThomPairMap : resolutionChartThomPair ⟶ resolutionThomPair :=
  TopPair.ofSubsetMap (TopCat.ofHom (OpenGluing.right resolutionTransition))
    fun z h => (resolutionThomComplement_right z).mpr h

/-- The first chart model agrees with the actual restriction of the resolution pair. -/
@[expose] def resolutionLeftThomPairIso : resolutionChartThomPair ≅
    OpenGluing.leftChartPair resolutionTransition resolutionThomComplement :=
  TopPair.ofSubsetIso (Homeomorph.refl (ℂ × ℂ))
    fun z => (resolutionThomComplement_left z).symm

/-- The second chart model agrees with the actual restriction of the resolution pair. -/
@[expose] def resolutionRightThomPairIso : resolutionChartThomPair ≅
    OpenGluing.rightChartPair resolutionTransition resolutionThomComplement :=
  TopPair.ofSubsetIso (Homeomorph.refl (ℂ × ℂ))
    fun z => (resolutionThomComplement_right z).symm

/-- The overlap model agrees with the actual restriction of the resolution pair. -/
@[expose] def resolutionOverlapThomPairIso : resolutionOverlapThomPair ≅
    OpenGluing.overlapChartPair resolutionTransition resolutionThomComplement :=
  TopPair.ofSubsetIso (Homeomorph.refl resolutionOverlap)
    fun z => (resolutionThomComplement_left z).symm

/-- The first chart model identification preserves the original map into the resolution. -/
theorem resolutionLeftThomPairIso_comp : resolutionLeftThomPairIso.hom ≫
    OpenGluing.leftChartPairMap resolutionTransition resolutionThomComplement =
      resolutionLeftThomPairMap := by
  apply TopPair.hom_ext_of_fst
  ext z
  change TopPair.Hom.fst (OpenGluing.leftChartPairMap _ _)
    (TopPair.Hom.fst resolutionLeftThomPairIso.hom z) = _
  erw [TopPair.ofSubsetMap_fst_apply, resolutionLeftThomPairIso,
    TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  exact (TopPair.ofSubsetMap_fst_apply _ _ z).symm

/-- The second chart model identification preserves the original map into the resolution. -/
theorem resolutionRightThomPairIso_comp : resolutionRightThomPairIso.hom ≫
    OpenGluing.rightChartPairMap resolutionTransition resolutionThomComplement =
      resolutionRightThomPairMap := by
  apply TopPair.hom_ext_of_fst
  ext z
  change TopPair.Hom.fst (OpenGluing.rightChartPairMap _ _)
    (TopPair.Hom.fst resolutionRightThomPairIso.hom z) = _
  erw [TopPair.ofSubsetMap_fst_apply, resolutionRightThomPairIso,
    TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  exact (TopPair.ofSubsetMap_fst_apply _ _ z).symm

/-- The overlap model identification commutes with the actual first chart inclusion. -/
theorem resolutionOverlapThomPairIso_left : resolutionOverlapThomPairIso.hom ≫
    OpenGluing.overlapLeftChartPairMap resolutionTransition resolutionThomComplement =
      resolutionOverlapLeftPairMap ≫ resolutionLeftThomPairIso.hom := by
  apply TopPair.hom_ext_of_fst
  ext z
  change TopPair.Hom.fst (OpenGluing.overlapLeftChartPairMap _ _)
    (TopPair.Hom.fst resolutionOverlapThomPairIso.hom z) =
      TopPair.Hom.fst resolutionLeftThomPairIso.hom
        (TopPair.Hom.fst resolutionOverlapLeftPairMap z)
  erw [TopPair.ofSubsetMap_fst_apply, resolutionOverlapThomPairIso,
    resolutionLeftThomPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
    resolutionOverlapLeftPairMap, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The overlap model identification commutes with the actual second chart transition. -/
theorem resolutionOverlapThomPairIso_right : resolutionOverlapThomPairIso.hom ≫
    OpenGluing.overlapRightChartPairMap resolutionTransition resolutionThomComplement =
      resolutionOverlapRightPairMap ≫ resolutionRightThomPairIso.hom := by
  apply TopPair.hom_ext_of_fst
  ext z
  change TopPair.Hom.fst (OpenGluing.overlapRightChartPairMap _ _)
    (TopPair.Hom.fst resolutionOverlapThomPairIso.hom z) =
      TopPair.Hom.fst resolutionRightThomPairIso.hom
        (TopPair.Hom.fst resolutionOverlapRightPairMap z)
  erw [TopPair.ofSubsetMap_fst_apply, resolutionOverlapThomPairIso,
    resolutionRightThomPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetIso_hom,
    TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
    resolutionOverlapRightPairMap, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The two normalized original chart Thom classes extend to the actual resolution pair. -/
theorem exists_resolutionThomClass :
    ∃ u : resolutionThomPair.singularCohomology Rℤ ℤ Rℤ 2,
      TopPair.singularCohomologyMap resolutionLeftThomPairMap 2 u =
        TopPair.singularCohomologyMap resolutionChartFiberPairMap 2 complexLocalThomClass ∧
      TopPair.singularCohomologyMap resolutionRightThomPairMap 2 u =
        TopPair.singularCohomologyMap resolutionChartFiberPairMap 2 complexLocalThomClass := by
  let a := TopPair.singularCohomologyMap resolutionChartFiberPairMap 2 complexLocalThomClass
  let eL := (asIso (TopPair.singularCohomologyMap
    (R := Rℤ) (k := ℤ) (M := Rℤ) resolutionLeftThomPairIso.hom 2)).toLinearEquiv
  let eR := (asIso (TopPair.singularCohomologyMap
    (R := Rℤ) (k := ℤ) (M := Rℤ) resolutionRightThomPairIso.hom 2)).toLinearEquiv
  have h : TopPair.singularCohomologyMap
      (OpenGluing.overlapLeftChartPairMap resolutionTransition resolutionThomComplement) 2
      (eL.symm a) = TopPair.singularCohomologyMap
        (OpenGluing.overlapRightChartPairMap resolutionTransition resolutionThomComplement) 2
        (eR.symm a) := by
    apply (asIso (TopPair.singularCohomologyMap
      (R := Rℤ) (k := ℤ) (M := Rℤ) resolutionOverlapThomPairIso.hom 2)).toLinearEquiv.injective
    change TopPair.singularCohomologyMap resolutionOverlapThomPairIso.hom 2
        (TopPair.singularCohomologyMap _ 2 (eL.symm a)) =
      TopPair.singularCohomologyMap resolutionOverlapThomPairIso.hom 2
        (TopPair.singularCohomologyMap _ 2 (eR.symm a))
    conv_lhs =>
      erw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
        resolutionOverlapThomPairIso_left, TopPair.singularCohomologyMap_comp,
        ConcreteCategory.comp_apply]
    conv_rhs =>
      erw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
        resolutionOverlapThomPairIso_right, TopPair.singularCohomologyMap_comp,
        ConcreteCategory.comp_apply]
    change TopPair.singularCohomologyMap _ 2 (eL (eL.symm a)) =
      TopPair.singularCohomologyMap _ 2 (eR (eR.symm a))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact resolutionChartThomClass_transition
  obtain ⟨u, hL, hR⟩ := OpenGluing.relativeCohomology_glue resolutionTransition
    resolutionThomComplement Rℤ Rℤ 2 (eL.symm a) (eR.symm a) h
  refine ⟨u, ?_, ?_⟩
  · erw [← resolutionLeftThomPairIso_comp, TopPair.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, hL]
    exact eL.apply_symm_apply a
  · erw [← resolutionRightThomPairIso_comp, TopPair.singularCohomologyMap_comp,
      ConcreteCategory.comp_apply, hR]
    exact eR.apply_symm_apply a

/-- An integral Thom class with the original normalized fibre-chart restrictions. -/
@[expose] def resolutionThomClass : resolutionThomPair.singularCohomology Rℤ ℤ Rℤ 2 :=
  exists_resolutionThomClass.choose

/-- The global class restricts to the normalized class in the first original chart. -/
theorem resolutionThomClass_left :
    TopPair.singularCohomologyMap resolutionLeftThomPairMap 2 resolutionThomClass =
      TopPair.singularCohomologyMap resolutionChartFiberPairMap 2 complexLocalThomClass :=
  exists_resolutionThomClass.choose_spec.1

/-- The global class restricts to the normalized class in the second original chart. -/
theorem resolutionThomClass_right :
    TopPair.singularCohomologyMap resolutionRightThomPairMap 2 resolutionThomClass =
      TopPair.singularCohomologyMap resolutionChartFiberPairMap 2 complexLocalThomClass :=
  exists_resolutionThomClass.choose_spec.2

end Smoothability.Kummer
