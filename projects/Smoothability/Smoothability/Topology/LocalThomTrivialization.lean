/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ThomRestriction
public import Smoothability.Topology.TrivialThomUniqueness

/-! # A bundle chart identifies original restricted Thom pairs and fibre restrictions

For any subset contained in the base set of an original linear bundle chart, the actual
restricted Thom pair identifies with that of the trivial bundle. The fibre inclusion square
commutes through the original continuous linear fibre equivalence. Thus the local Thom
condition is preserved and reflected over every commutative ring, and a unique original
mod-two Thom class exists on every such subset. The subset need not be open or nonempty.

This gives the local uniqueness used on overlaps in the finite-cover argument of
Milnor--Stasheff, *Characteristic Classes*, Section 10, Theorem 10.2, pp. 106--109.
-/

public section

open Bundle CategoryTheory Limits Topology TauCeti
open scoped Bundle
noncomputable section
namespace Smoothability

variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] (U : Set B) (hU : U ⊆ e.baseSet)

/-- An original linear bundle chart identifies the restricted Thom pair with a trivial one. -/
@[expose] def thomPairOnTrivializationIso : thomPairOn F E U ≅ thomPair F (Bundle.Trivial U F) :=
  TopPair.ofSubsetIso
    ((e.preimageHomeomorph hU).trans (Bundle.Trivial.homeomorphProd U F).symm) (fun p => by
      change p.val ∈ zeroSectionCompl F E ↔ _
      rw [mem_zeroSectionCompl, mem_zeroSectionCompl]
      change p.val.2 ≠ 0 ↔ (e.preimageHomeomorph hU p).2 ≠ 0
      rw [Trivialization.preimageHomeomorph_apply]
      rw [← e.continuousLinearEquivAt_apply' (R := ℝ) p.val (e.mem_source.mpr (hU p.property))]
      exact (e.continuousLinearEquivAt ℝ p.val.proj (hU p.property)).map_ne_zero_iff.symm)

/-- The ambient component is the original chart on the original vector. -/
theorem thomPairOnTrivializationIso_hom_fst_apply (p : (π F E) ⁻¹' U) :
    TopPair.Hom.fst (thomPairOnTrivializationIso F E e U hU).hom p =
      (Bundle.Trivial.homeomorphProd U F).symm (e.preimageHomeomorph hU p) := by
  unfold thomPairOnTrivializationIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The original fibre chart identifies its zero-complement pair with the model fibre pair. -/
@[expose] def thomFiberTrivializationIso (b : B) (hb : b ∈ U) :
    TopPair.ofSubset (X := TopCat.of (E b)) ({0}ᶜ : Set (E b)) ≅
      TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F) :=
  TopPair.ofSubsetIso (e.continuousLinearEquivAt ℝ b (hU hb)).toHomeomorph
    (fun _ => (e.continuousLinearEquivAt ℝ b (hU hb)).map_ne_zero_iff.symm)

/-- The original fibre pair map is the original linear chart on that fibre. -/
theorem thomFiberTrivializationIso_hom_fst_apply (b : B) (hb : b ∈ U) (v : E b) :
    TopPair.Hom.fst (thomFiberTrivializationIso F E e U hU b hb).hom v =
      e.continuousLinearEquivAt ℝ b (hU hb) v := by
  unfold thomFiberTrivializationIso
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The local pair identification commutes with the original fibre inclusions. -/
theorem fiberThomPairMapOn_comp_thomPairOnTrivializationIso (b : B) (hb : b ∈ U) :
    fiberThomPairMapOn F E U b hb ≫ (thomPairOnTrivializationIso F E e U hU).hom =
      (thomFiberTrivializationIso F E e U hU b hb).hom ≫
        fiberThomPairMap F (Bundle.Trivial U F) ⟨b, hb⟩ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  let p : (π F E) ⁻¹' U := TopPair.Hom.fst (fiberThomPairMapOn F E U b hb) v
  have hp : p.val = TotalSpace.mk b v := fiberThomPairMapOn_fst_apply F E U b hb v
  have he : e.preimageHomeomorph hU p =
      (⟨b, hb⟩, e.continuousLinearEquivAt ℝ b (hU hb) v) := by
    rw [Trivialization.preimageHomeomorph_apply]
    apply Prod.ext
    · exact Subtype.ext (congrArg TotalSpace.proj hp)
    · exact (congrArg (fun w : TotalSpace F E => (e w).2) hp).trans
        (e.continuousLinearEquivAt_apply' (R := ℝ) (TotalSpace.mk b v)
          (e.mem_source.mpr (hU hb))).symm
  change TopPair.Hom.fst (thomPairOnTrivializationIso F E e U hU).hom p =
    TopPair.Hom.fst (fiberThomPairMap F (Bundle.Trivial U F) ⟨b, hb⟩)
      (TopPair.Hom.fst (thomFiberTrivializationIso F E e U hU b hb).hom v)
  have hf := thomFiberTrivializationIso_hom_fst_apply F E e U hU b hb v
  have hm : (Bundle.Trivial.homeomorphProd U F).symm
      (⟨b, hb⟩, e.continuousLinearEquivAt ℝ b (hU hb) v) =
    TotalSpace.mk (F := F) (E := Bundle.Trivial U F) ⟨b, hb⟩
      (TopPair.Hom.fst (thomFiberTrivializationIso F E e U hU b hb).hom v) :=
    congrArg (fun w : F => TotalSpace.mk (F := F) (E := Bundle.Trivial U F) ⟨b, hb⟩ w) hf.symm
  exact (thomPairOnTrivializationIso_hom_fst_apply F E e U hU p).trans
    ((congrArg (Bundle.Trivial.homeomorphProd U F).symm he).trans
      (hm.trans (fiberThomPairMap_fst_apply F (Bundle.Trivial U F) ⟨b, hb⟩ _).symm))

variable (K : Type) [CommRing K]

/-- The chart-pair map preserves and reflects the generator condition on each original fibre. -/
theorem span_fiberThomPairMapOn_trivialization_iff
    (u : (thomPair F (Bundle.Trivial U F)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F)) (b : B) (hb : b ∈ U) :
    Submodule.span K (Set.singleton (TopPair.singularCohomologyMap
      (fiberThomPairMapOn F E U b hb) (Module.finrank ℝ F)
        (TopPair.singularCohomologyMap (thomPairOnTrivializationIso F E e U hU).hom
          (Module.finrank ℝ F) u))) = ⊤ ↔
    Submodule.span K (Set.singleton (TopPair.singularCohomologyMap
      (fiberThomPairMap F (Bundle.Trivial U F) ⟨b, hb⟩) (Module.finrank ℝ F) u)) = ⊤ := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMapOn_comp_thomPairOnTrivializationIso,
    TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  let T := TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
    (Module.finrank ℝ F)
  let l := (T.mapIso (thomFiberTrivializationIso F E e U hU b hb).op).toLinearEquiv
  let v : T.obj (Opposite.op (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F))) :=
    TopPair.singularCohomologyMap
    (fiberThomPairMap F (Bundle.Trivial U F) ⟨b, hb⟩) (Module.finrank ℝ F) u
  change Submodule.span K {l v} = ⊤ ↔ Submodule.span K {v} = ⊤
  have hspan := Submodule.span_image_linearEquiv l (s := {v})
  simp only [Set.image_singleton] at hspan
  exact (iff_of_eq (congrArg (· = ⊤) hspan)).trans Submodule.map_eq_top_iff

/-- The original chart identifies local Thom classes with trivial-bundle Thom classes. -/
theorem isThomClassOn_trivialization_iff
    (u : (thomPair F (Bundle.Trivial U F)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F)) :
    IsThomClassOn F E K U
      (TopPair.singularCohomologyMap (thomPairOnTrivializationIso F E e U hU).hom
        (Module.finrank ℝ F) u) ↔ IsThomClass F (Bundle.Trivial U F) u := by
  rw [isThomClassOn_iff, isThomClass_iff]
  constructor
  · rintro ⟨hfin, hu⟩
    refine ⟨hfin, fun x => ?_⟩
    exact (span_fiberThomPairMapOn_trivialization_iff F E e U hU K u x.val x.property).mp
      (hu x.val x.property)
  · rintro ⟨hfin, hu⟩
    refine ⟨hfin, fun b hb => ?_⟩
    exact (span_fiberThomPairMapOn_trivialization_iff F E e U hU K u b hb).mpr (hu ⟨b, hb⟩)

include e hU in
/-- Every subset contained in one linear bundle chart has a unique original mod-two Thom class. -/
theorem existsUnique_isThomClassOn_of_subset_trivialization [FiniteDimensional ℝ F] :
    ∃! u : (thomPairOn F E U).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClassOn F E (ZMod 2) U u := by
  let C := TopPair.singularCohomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
    (ModuleCat.of (ZMod 2) (ZMod 2)) (Module.finrank ℝ F)
  let c := (C.mapIso (thomPairOnTrivializationIso F E e U hU).op).toLinearEquiv
  have hi (u) : IsThomClassOn F E (ZMod 2) U (c u) ↔
      IsThomClass F (Bundle.Trivial U F) u :=
    isThomClassOn_trivialization_iff F E e U hU (ZMod 2) u
  obtain ⟨u, hu, huniq⟩ := existsUnique_isThomClass_trivial_modTwo U F
  refine ⟨c u, (hi u).mpr hu, fun v hv => ?_⟩
  have hv' : IsThomClass F (Bundle.Trivial U F) (c.symm v) :=
    (hi (c.symm v)).mp
      ((congrArg (IsThomClassOn F E (ZMod 2) U) (c.apply_symm_apply v)).mpr hv)
  exact (c.apply_symm_apply v).symm.trans (congrArg c (huniq (c.symm v) hv'))

end Smoothability
