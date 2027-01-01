/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LocalThomTrivialization

/-! # Detection and vanishing on original chart-restricted Thom pairs

For any subset contained in an original linear bundle chart, field-valued Thom cohomology
vanishes below the real fibre rank. In the rank degree the original fibre inclusions detect
classes. Both conclusions are transported through the original chart pair and fibre maps.
-/

public section

open Bundle CategoryTheory Limits TauCeti
open scoped Bundle
noncomputable section
namespace Smoothability
variable {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] (U : Set B) (hU : U ⊆ e.baseSet)

/-- The original chart-fibre square induces the original equality of cohomology restrictions. -/
theorem fiberThomPairMapOn_cohomology_trivialization (K : Type) [CommRing K] (n : ℕ)
    (u : (thomPair F (Bundle.Trivial U F)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) (b : B) (hb : b ∈ U) :
    TopPair.singularCohomologyMap (fiberThomPairMapOn F E U b hb) n
      (TopPair.singularCohomologyMap (thomPairOnTrivializationIso F E e U hU).hom n u) =
    TopPair.singularCohomologyMap (thomFiberTrivializationIso F E e U hU b hb).hom n
      (TopPair.singularCohomologyMap (fiberThomPairMap F (Bundle.Trivial U F) ⟨b, hb⟩) n u) := by
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
    fiberThomPairMapOn_comp_thomPairOnTrivializationIso,
    TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

include e hU in
/-- Original cohomology on any chart-contained subset vanishes below the real fibre rank. -/
theorem subsingleton_thomPairOn_cohomology_of_subset_trivialization
    (K : Type) [Field K] [FiniteDimensional ℝ F] (q : ℕ) (hq : q < Module.finrank ℝ F) :
    Subsingleton ((thomPairOn F E U).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) q) := by
  let C := TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) q
  let c := (C.mapIso (thomPairOnTrivializationIso F E e U hU).op).toLinearEquiv
  have hz := subsingleton_thomPair_trivial_cohomology U F K q hq
  exact ⟨fun a b => c.symm.injective (@Subsingleton.elim _ hz (c.symm a) (c.symm b))⟩

include e hU in
/-- The original fibres detect rank-degree cohomology on any subset contained in a linear chart. -/
theorem thomPairOnCohomology_ext_of_subset_trivialization
    (K : Type) [Field K] [FiniteDimensional ℝ F]
    (a b : (thomPairOn F E U).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (hab : ∀ (x : B) (hx : x ∈ U),
      TopPair.singularCohomologyMap (fiberThomPairMapOn F E U x hx) (Module.finrank ℝ F) a =
      TopPair.singularCohomologyMap (fiberThomPairMapOn F E U x hx) (Module.finrank ℝ F) b) :
    a = b := by
  let C := TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
    (Module.finrank ℝ F)
  let c := (C.mapIso (thomPairOnTrivializationIso F E e U hU).op).toLinearEquiv
  apply c.symm.injective
  apply trivialThomCohomology_ext U F K
  rintro ⟨x, hx⟩
  let d := (C.mapIso (thomFiberTrivializationIso F E e U hU x hx).op).toLinearEquiv
  apply d.injective
  change TopPair.singularCohomologyMap (thomFiberTrivializationIso F E e U hU x hx).hom
      (Module.finrank ℝ F) (TopPair.singularCohomologyMap
        (fiberThomPairMap F (Bundle.Trivial U F) ⟨x, hx⟩) (Module.finrank ℝ F) (c.symm a)) =
    TopPair.singularCohomologyMap (thomFiberTrivializationIso F E e U hU x hx).hom
      (Module.finrank ℝ F) (TopPair.singularCohomologyMap
        (fiberThomPairMap F (Bundle.Trivial U F) ⟨x, hx⟩) (Module.finrank ℝ F) (c.symm b))
  have ha := fiberThomPairMapOn_cohomology_trivialization F E e U hU K
    (Module.finrank ℝ F) (c.symm a) x hx
  have hb := fiberThomPairMapOn_cohomology_trivialization F E e U hU K
    (Module.finrank ℝ F) (c.symm b) x hx
  have hab' : TopPair.singularCohomologyMap (fiberThomPairMapOn F E U x hx)
      (Module.finrank ℝ F) (c (c.symm a)) =
    TopPair.singularCohomologyMap (fiberThomPairMapOn F E U x hx)
      (Module.finrank ℝ F) (c (c.symm b)) :=
    (congrArg (TopPair.singularCohomologyMap (fiberThomPairMapOn F E U x hx)
      (Module.finrank ℝ F)) (c.apply_symm_apply a)).trans
      ((hab x hx).trans (congrArg (TopPair.singularCohomologyMap
        (fiberThomPairMapOn F E U x hx) (Module.finrank ℝ F)) (c.apply_symm_apply b)).symm)
  exact ha.symm.trans (hab'.trans hb)

end Smoothability
