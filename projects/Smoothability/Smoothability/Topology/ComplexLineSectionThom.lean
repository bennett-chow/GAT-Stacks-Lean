/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LineSectionTrivialization
public import Smoothability.Topology.ComplexLocalCohomology
public import TauCeti.Topology.VectorBundle.EulerClass

/-! # Actual Thom classes from nonzero sections of complex line bundles

The normalized coefficient is a map of the original Thom pair into the punctured complex
plane. Pulling back positive winding gives an integral class generating every actual fibre.
-/

public section
noncomputable section

open Bundle CategoryTheory TauCeti

namespace Smoothability

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]
variable (e₀ : F ≃L[ℂ] ℂ) (s : ∀ x, E x) (hs : ∀ x, s x ≠ 0)
  (hsC : Continuous fun x => TotalSpace.mk' F x (s x))

local instance complexLineThomLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ
local notation "Pℂ" => TopPair.ofSubset (X := TopCat.of ℂ) ({0}ᶜ : Set ℂ)

/-- The actual normalized coefficient is a map of Thom pairs. -/
@[expose] def complexLineSectionPairMap : thomPair F E ⟶ Pℂ :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun v : TotalSpace F E => lineSectionFiberEquiv e₀ s hs v.proj v.2,
      continuous_lineSectionCoefficient e₀ s hs hsC⟩)
    fun v hv => by
      change lineSectionFiberEquiv e₀ s hs v.proj v.2 ≠ 0
      exact (lineSectionFiberEquiv e₀ s hs v.proj).map_ne_zero_iff.mpr
        (mem_zeroSectionCompl.mp hv)

/-- Its restriction to each original fibre is an isomorphism of local pairs. -/
@[expose] def complexLineSectionFiberPairIso (x : B) :
    TopPair.ofSubset (X := TopCat.of (E x)) ({0}ᶜ : Set (E x)) ≅ Pℂ :=
  TopPair.ofSubsetIso (lineSectionFiberEquiv e₀ s hs x).toHomeomorph
    fun _ => (lineSectionFiberEquiv e₀ s hs x).map_ne_zero_iff.symm

/-- The fibrewise pair isomorphism agrees with the restriction of the total-space map. -/
theorem fiberThomPairMap_comp_complexLineSectionPairMap (x : B) :
    fiberThomPairMap F E x ≫ complexLineSectionPairMap e₀ s hs hsC =
      (complexLineSectionFiberPairIso e₀ s hs x).hom := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  change TopPair.Hom.fst (complexLineSectionPairMap e₀ s hs hsC)
    (TopPair.Hom.fst (fiberThomPairMap F E x) v) = _
  erw [fiberThomPairMap_fst_apply]
  erw [complexLineSectionPairMap, TopPair.ofSubsetMap_fst_apply,
    complexLineSectionFiberPairIso, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  rfl

/-- The integral degree-two class is the actual pullback of positive complex winding. -/
@[expose] def complexLineSectionThomClass :
    (thomPair F E).singularCohomology Rℤ ℤ Rℤ 2 :=
  TopPair.singularCohomologyMap (complexLineSectionPairMap e₀ s hs hsC) 2
    complexLocalThomClass

/-- On every original fibre, the constructed class is the pullback of positive winding by
its normalized complex-linear coordinate. -/
theorem complexLineSectionThomClass_fiber (x : B) :
    TopPair.singularCohomologyMap (fiberThomPairMap F E x) 2
        (complexLineSectionThomClass e₀ s hs hsC) =
      TopPair.singularCohomologyMap (complexLineSectionFiberPairIso e₀ s hs x).hom 2
        complexLocalThomClass := by
  unfold complexLineSectionThomClass
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMap_comp_complexLineSectionPairMap]

/-- Every fibre restriction generates the entire original local integral cohomology group. -/
theorem span_complexLineSectionThomClass_fiber (x : B) :
    Submodule.span ℤ {(TopPair.singularCohomologyMap (fiberThomPairMap F E x) 2
      (complexLineSectionThomClass e₀ s hs hsC))} = ⊤ := by
  rw [complexLineSectionThomClass_fiber]
  let e : (Pℂ).singularCohomology Rℤ ℤ Rℤ 2 ≃ₗ[ℤ]
      (TopPair.ofSubset (X := TopCat.of (E x)) ({0}ᶜ : Set (E x))).singularCohomology
        Rℤ ℤ Rℤ 2 := ((TopPair.singularCohomologyFunctor Rℤ ℤ Rℤ 2).mapIso
    (complexLineSectionFiberPairIso e₀ s hs x).op).toLinearEquiv
  refine (Submodule.span_singleton_eq_top_iff ℤ _).mpr fun a => ?_
  obtain ⟨m, hm⟩ := (Submodule.span_singleton_eq_top_iff ℤ _).mp
    span_complexLocalThomClass (e.symm a)
  refine ⟨m, ?_⟩
  exact (e.map_smul' m complexLocalThomClass).symm.trans
    ((congrArg e hm).trans (e.apply_symm_apply a))

end Smoothability
