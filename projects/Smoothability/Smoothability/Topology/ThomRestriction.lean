/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyOpenCover
public import TauCeti.Topology.VectorBundle.EulerClass

/-! # Original Thom pairs restricted over subsets of the base

The restrictions use the original total-space subtypes, with their inherited topologies.
The original fibre inclusion squares commute under restriction and inclusion into the full
bundle. The local Thom condition is precisely finite-dimensionality of the model fibre and
generation on every original fibre over the displayed subset.
-/

public section

open Bundle CategoryTheory TauCeti
open scoped Bundle
noncomputable section
namespace Smoothability

section Pair
variable {B : Type} [TopologicalSpace B] (F : Type) [TopologicalSpace F] (E : B → Type)
  [∀ b, TopologicalSpace (E b)] [∀ b, Zero (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E]

/-- The actual Thom pair restricted to the original vectors based in U. -/
abbrev thomPairOn (U : Set B) : TopPair.{0} :=
  TopPair.interPair (X := TopCat.of (TotalSpace F E)) ((π F E) ⁻¹' U) (zeroSectionCompl F E)

/-- The original inclusion between Thom pairs restricted to nested base subsets. -/
abbrev thomPairOnInclusion {U V : Set B} (h : U ⊆ V) : thomPairOn F E U ⟶ thomPairOn F E V :=
  interPairInclusion (X := TopCat.of (TotalSpace F E))
    (zeroSectionCompl F E) (Set.preimage_mono h)

/-- The original fibre pair maps to the Thom pair over any subset containing its base point. -/
@[expose] def fiberThomPairMapOn (U : Set B) (b : B) (hb : b ∈ U) :
    TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b)) ⟶ thomPairOn F E U :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun v => (⟨TotalSpace.mk b v, hb⟩ : (π F E) ⁻¹' U),
      (FiberBundle.continuous_totalSpaceMk F E b).subtype_mk _⟩)
    (fun _ hv => mem_zeroSectionCompl.mpr hv)

/-- The restricted fibre map is the original total-space constructor. -/
theorem fiberThomPairMapOn_fst_apply (U : Set B) (b : B) (hb : b ∈ U) (v : E b) :
    (TopPair.Hom.fst (fiberThomPairMapOn F E U b hb) v).val = TotalSpace.mk b v := by
  unfold fiberThomPairMapOn
  exact congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply
    (X := TopCat.of (E b)) (B := {0}ᶜ)
    (Y := TopCat.of ((π F E) ⁻¹' U)) (B' := Subtype.val ⁻¹' zeroSectionCompl F E) _ _ v)

/-- Inclusion of a restricted fibre into the full pair is the original fibre inclusion. -/
theorem fiberThomPairMapOn_comp_excision (U : Set B) (b : B) (hb : b ∈ U) :
    fiberThomPairMapOn F E U b hb ≫
      TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
        ((π F E) ⁻¹' U) (zeroSectionCompl F E) = fiberThomPairMap F E b := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  exact (TopPair.excisionMap_fst_apply _ _ _).trans
    ((fiberThomPairMapOn_fst_apply F E U b hb v).trans (fiberThomPairMap_fst_apply F E b v).symm)

/-- Original fibre inclusions commute with restriction over nested base subsets. -/
theorem fiberThomPairMapOn_comp_inclusion {U V : Set B} (h : U ⊆ V)
    (b : B) (hb : b ∈ U) :
    fiberThomPairMapOn F E U b hb ≫ thomPairOnInclusion F E h =
      fiberThomPairMapOn F E V b (h hb) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  apply Subtype.ext
  change (TopPair.Hom.fst (thomPairOnInclusion F E h)
    (TopPair.Hom.fst (fiberThomPairMapOn F E U b hb) v)).val = _
  exact (TopPair.interPairMap_fst_apply (𝟙 (TopCat.of (TotalSpace F E))) _ _
    (TopPair.Hom.fst (fiberThomPairMapOn F E U b hb) v)).trans
    ((fiberThomPairMapOn_fst_apply F E U b hb v).trans
      (fiberThomPairMapOn_fst_apply F E V b (h hb) v).symm)

end Pair

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, TopologicalSpace (E b)] [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] (K : Type) [CommRing K]

/-- A relative class over U is Thom when it generates on every original fibre over U. -/
@[expose] def IsThomClassOn (U : Set B)
    (u : (thomPairOn F E U).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F)) : Prop :=
  FiniteDimensional ℝ F ∧ ∀ (b : B) (hb : b ∈ U),
    Submodule.span K (Set.singleton (TopPair.singularCohomologyMap
      (fiberThomPairMapOn F E U b hb) (Module.finrank ℝ F) u)) = ⊤

/-- The local Thom condition uses only the original fibre restrictions. -/
theorem isThomClassOn_iff (U : Set B)
    (u : (thomPairOn F E U).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F)) :
    IsThomClassOn F E K U u ↔ FiniteDimensional ℝ F ∧ ∀ (b : B) (hb : b ∈ U),
      Submodule.span K (Set.singleton (TopPair.singularCohomologyMap
        (fiberThomPairMapOn F E U b hb) (Module.finrank ℝ F) u)) = ⊤ := Iff.rfl

/-- Restricting a local Thom class preserves its original fibre generators. -/
theorem IsThomClassOn.restrict {U V : Set B} (h : U ⊆ V)
    (u : (thomPairOn F E V).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (hu : IsThomClassOn F E K V u) :
    IsThomClassOn F E K U
      (TopPair.singularCohomologyMap (thomPairOnInclusion F E h) (Module.finrank ℝ F) u) := by
  refine ⟨hu.1, fun b hb => ?_⟩
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMapOn_comp_inclusion]
  exact hu.2 b (h hb)

/-- A global original Thom class restricts to a local one over every subset. -/
theorem isThomClassOn_of_isThomClass (U : Set B)
    (u : (thomPair F E).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (hu : IsThomClass F E u) :
    IsThomClassOn F E K U
      (TopPair.singularCohomologyMap
        (TopPair.excisionMap (X := TopCat.of (TotalSpace F E))
          ((π F E) ⁻¹' U) (zeroSectionCompl F E)) (Module.finrank ℝ F) u) := by
  refine ⟨(isThomClass_iff.mp hu).1, fun b hb => ?_⟩
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMapOn_comp_excision]
  exact (isThomClass_iff.mp hu).2 b

end Smoothability
