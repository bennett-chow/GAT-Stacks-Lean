/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TrivialRankFourCup
public import Smoothability.Topology.LocalThomTrivialization

/-! # Original Thom cup over a subset of one linear bundle chart

The pair map, projection and class are the original bundle constructions. Transport
through the chart proves bijectivity without a connectedness or nonemptiness assumption.
-/

public section
noncomputable section
open Bundle CategoryTheory TauCeti
open scoped Bundle
namespace Smoothability

section Projection
variable {B : Type} [TopologicalSpace B] (F : Type) [TopologicalSpace F]
  (E : B → Type) [∀ b, TopologicalSpace (E b)] [∀ b, Zero (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- The original bundle projection restricted over the displayed subset of its base. -/
@[expose] def thomPairOnProjection (U : Set B) : (thomPairOn F E U).fst ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun p => ⟨p.val.proj, p.property⟩,
    ((FiberBundle.continuous_proj F E).comp continuous_subtype_val).subtype_mk _⟩

/-- Restricted bundle projection commutes with inclusion of original base subsets. -/
theorem thomPairOnProjection_inclusion {U V : Set B} (h : U ⊆ V) :
    TopPair.Hom.fst (thomPairOnInclusion F E h) ≫ thomPairOnProjection F E V =
      thomPairOnProjection F E U ≫
        TopCat.ofHom ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩ := by
  apply TopCat.ext
  intro p
  apply Subtype.ext
  change (TopPair.Hom.fst (thomPairOnInclusion F E h) p).val.proj = p.val.proj
  exact congrArg TotalSpace.proj
    (TopPair.interPairMap_fst_apply (𝟙 (TopCat.of (TotalSpace F E))) _ _ p)

end Projection

variable {B : Type} [TopologicalSpace B]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] (U : Set B) (hU : U ⊆ e.baseSet)

/-- The original restricted chart pair map preserves the actual bundle projection. -/
theorem thomPairOnTrivializationIso_comp_projection :
    TopPair.Hom.fst (thomPairOnTrivializationIso F E e U hU).hom ≫
      trivialBundleProjection U F = thomPairOnProjection F E U := by
  apply TopCat.ext
  intro p
  change (TopPair.Hom.fst (thomPairOnTrivializationIso F E e U hU).hom p).proj =
    (⟨p.val.proj, p.property⟩ : U)
  erw [thomPairOnTrivializationIso_hom_fst_apply, Trivialization.preimageHomeomorph_apply]
  rfl

include e hU in
/-- Every actual mod-two Thom class over a subset of one original rank-four linear chart
induces a bijective projection cup map in every base degree. -/
theorem relativeSingularCup_isThomClassOn_rankFour_bijective_of_subset_trivialization
    (hF : Module.finrank ℝ F = 4) (q : ℕ)
    (u : (thomPairOn F E U).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F))
    (hu : IsThomClassOn F E (ZMod 2) U u) :
    Function.Bijective (fun a : (TopCat.of U).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) q =>
      relativeSingularCup (ZMod 2) (thomPairOn F E U) 4 q (4 + q) rfl (hF ▸ u)
        (TopCat.singularCohomologyMap (thomPairOnProjection F E U) q a)) := by
  let C := TopPair.singularCohomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ F)
  let c := (C.mapIso (thomPairOnTrivializationIso F E e U hU).op).toLinearEquiv
  let v : (thomPair F (Bundle.Trivial U F)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F) := c.symm u
  have hcu : TopPair.singularCohomologyMap (thomPairOnTrivializationIso F E e U hU).hom
      (Module.finrank ℝ F) v = u := c.apply_symm_apply u
  have hv : IsThomClass F (Bundle.Trivial U F) v := by
    apply (isThomClassOn_trivialization_iff F E e U hU (ZMod 2) v).mp
    rw [hcu]
    exact hu
  have hcast (n m : ℕ) (h : n = m)
      (x : (thomPair F (Bundle.Trivial U F)).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n) :
      (h ▸ TopPair.singularCohomologyMap (thomPairOnTrivializationIso F E e U hU).hom n x) =
        TopPair.singularCohomologyMap (thomPairOnTrivializationIso F E e U hU).hom m
          (h ▸ x) := by
    subst m
    rfl
  have hfour : TopPair.singularCohomologyMap (thomPairOnTrivializationIso F E e U hU).hom
      4 (hF ▸ v) = (hF ▸ u) := by
    rw [← hcast, hcu]
  have hb := (relativeSingularCup_projection_bijective_iff_of_iso (ZMod 2)
    (thomPairOnTrivializationIso F E e U hU) (thomPairOnProjection F E U)
    (trivialBundleProjection U F) (thomPairOnTrivializationIso_comp_projection F E e U hU)
      4 q (4 + q) rfl (hF ▸ v)).mpr
        (relativeSingularCup_isThomClass_trivial_rankFour_bijective U F hF q v hv)
  rw [hfour] at hb
  exact hb

end Smoothability
