/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCupEvaluation

/-! # Actual relative intersection forms and localization of the global pairing -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace Smoothability

variable (k : Type) [CommRing k] (P : TopPair.{0})
variable [Subsingleton (singularModuleCohomology k 1 P.snd)]
  [Subsingleton (singularModuleCohomology k 2 P.snd)]

/-- Vanishing of the subspace cohomology in degrees one and two makes the original relative
degree-two cohomology map an isomorphism. -/
theorem relativeCohomologyTwo_bijective :
    Function.Bijective
      (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) 2) := by
  have hm : Mono (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) 2) :=
    (P.singularCohomology_exact_relative (ModuleCat.of k k) k (ModuleCat.of k k) 1 2).mono_g
      ((ModuleCat.isZero_of_subsingleton (singularModuleCohomology k 1 P.snd)).eq_of_src _ _)
  have he : Epi (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) 2) :=
    (P.singularCohomology_exact_space (ModuleCat.of k k) k (ModuleCat.of k k) 2).epi_f
      ((ModuleCat.isZero_of_subsingleton (singularModuleCohomology k 2 P.snd)).eq_of_tgt _ _)
  let : IsIso (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) 2) :=
    isIso_of_mono_of_epi _
  exact (asIso (P.singularCohomologyπ (ModuleCat.of k k) k
    (ModuleCat.of k k) 2)).toLinearEquiv.bijective

/-- The actual relative-to-absolute degree-two cohomology equivalence. -/
@[expose] def relativeCohomologyTwoEquiv :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 ≃ₗ[k]
      singularModuleCohomology k 2 P.fst :=
  LinearEquiv.ofBijective
    (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) 2).hom
    (relativeCohomologyTwo_bijective k P)

/-- The actual relative intersection form on the absolute middle cohomology of the piece. -/
@[expose] def relativeIntersectionForm (u : relativeModuleHomology k P 4) :
    LinearMap.BilinForm k (singularModuleCohomology k 2 P.fst) :=
  (relativeModuleIntersection k P u).comp (relativeCohomologyTwoEquiv k P).symm.toLinearMap

/-- The relative form is evaluated using the unique actual relative lift of the first class. -/
theorem relativeIntersectionForm_apply (u : relativeModuleHomology k P 4)
    (a b : singularModuleCohomology k 2 P.fst) :
    relativeIntersectionForm k P u a b =
      relativeModuleEvaluation k P 4
        (relativeSingularCup k P 2 2 4 rfl ((relativeCohomologyTwoEquiv k P).symm a) b) u := rfl

/-- Localization of the global intersection value to a piece. The cycle comparison is the
actual map of relative homology, and the first global class vanishes on the discarded subspace. -/
theorem relativeIntersectionForm_localization {Q : TopPair.{0}} (f : P ⟶ Q)
    (c : relativeModuleHomology k P 4) (u : singularModuleHomology k 4 Q.fst)
    (hcu : TopPair.singularHomologyMap f (ModuleCat.of k k) 4 c =
      Q.singularHomologyπ (ModuleCat.of k k) 4 u)
    (a b : singularModuleCohomology k 2 Q.fst)
    (ha : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) Q.map 2 a = 0) :
    relativeIntersectionForm k P c
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 a)
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 b) =
    singularModuleIntersection k u a b := by
  obtain ⟨α, hα⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (Q.singularCohomology_exact_space (ModuleCat.of k k) k (ModuleCat.of k k) 2) a ha
  have he : (relativeCohomologyTwoEquiv k P).symm
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 a) =
      TopPair.singularCohomologyMap f 2 α := by
    apply (relativeCohomologyTwoEquiv k P).injective
    rw [LinearEquiv.apply_symm_apply]
    change TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 a =
      P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) 2
        (TopPair.singularCohomologyMap f 2 α)
    rw [← hα]
    exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality
      (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f 2) α
  rw [relativeIntersectionForm_apply, he, relativeSingularCup_naturality,
    relativeModuleEvaluation_natural, hcu, relativeSingularCup_evaluation_absolute, hα]
  rfl

end Smoothability
