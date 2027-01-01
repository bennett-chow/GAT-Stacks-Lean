/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.FourManifoldTopEvaluation
public import Smoothability.Topology.RelativeIntersection
public import Smoothability.Topology.TrivialThomUniqueness

/-! # Top relative-to-absolute cohomology at a point of an original closed four-manifold -/

public section

open CategoryTheory Limits DifferentialGeometry.Topology IndexTheory.Donaldson
noncomputable section
namespace Smoothability
variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]

/-- The actual integral second homology of a once-punctured closed four-manifold is projective. -/
theorem singularModuleHomologyTwo_punctured_projective (x : X) :
    Module.Projective ℤ (singularModuleHomology ℤ 2 ↥({x}ᶜ : Set X)) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 X
  have := singularModuleHomologyTwo_projective X u hu
  let j := LinearEquiv.ofBijective (integralSingularHomologyMap 2
    (singularSubspaceInclusion ({x}ᶜ : Set X)))
      (integralHomologyMap_compl_singleton_bijective (E := Model4) 2 2 (by simp) (by omega) x)
  let e := (integralSingularHomologyModuleEquiv 2 ↥({x}ᶜ : Set X)).symm.trans
    (j.trans (integralSingularHomologyModuleEquiv 2 X))
  exact Module.Projective.of_equiv e.symm

/-- Actual third cohomology of the punctured manifold vanishes over every commutative ring. -/
theorem isZero_singularModuleCohomology_three_punctured (K : Type) [CommRing K] (x : X) :
    IsZero (singularModuleCohomology K 3 ↥({x}ᶜ : Set X)) := by
  have := singularModuleHomologyTwo_punctured_projective X x
  have : Projective (singularModuleHomology ℤ 2 ↥({x}ᶜ : Set X)) :=
    ModuleCat.projective_of_categoryTheory_projective _
  have := integralHomologyThree_punctured_subsingleton (M := X) x
  have : Subsingleton (singularModuleHomology ℤ 3 ↥({x}ᶜ : Set X)) :=
    (integralSingularHomologyModuleEquiv 3 ↥({x}ᶜ : Set X)).surjective.subsingleton
  have : Subsingleton (singularModuleCohomology K 3 ↥({x}ᶜ : Set X)) :=
    (integralCoefficientEvaluation_bijective K ↥({x}ᶜ : Set X) 2).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- Actual fourth cohomology of the punctured manifold vanishes over every commutative ring. -/
theorem isZero_singularModuleCohomology_four_punctured (K : Type) [CommRing K] (x : X) :
    IsZero (singularModuleCohomology K 4 ↥({x}ᶜ : Set X)) := by
  have := integralHomologyThree_punctured_subsingleton (M := X) x
  have : Subsingleton (singularModuleHomology ℤ 3 ↥({x}ᶜ : Set X)) :=
    (integralSingularHomologyModuleEquiv 3 ↥({x}ᶜ : Set X)).surjective.subsingleton
  have : Projective (singularModuleHomology ℤ 3 ↥({x}ᶜ : Set X)) :=
    (ModuleCat.isZero_of_subsingleton _).projective
  have := integralHomologyFour_punctured_subsingleton (M := X) x
  have : Subsingleton (singularModuleHomology ℤ 4 ↥({x}ᶜ : Set X)) :=
    (integralSingularHomologyModuleEquiv 4 ↥({x}ᶜ : Set X)).surjective.subsingleton
  have : Subsingleton (singularModuleCohomology K 4 ↥({x}ᶜ : Set X)) :=
    (integralCoefficientEvaluation_bijective K ↥({x}ᶜ : Set X) 3).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- The original local-to-global top cohomology map is an isomorphism over any commutative ring. -/
theorem isIso_singularCohomologyπ_point_four (K : Type) [CommRing K] (x : X) :
    IsIso ((TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularCohomologyπ
      (ModuleCat.of K K) K (ModuleCat.of K K) 4) := by
  let P := TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)
  have : Mono (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) 4) :=
    (P.singularCohomology_exact_relative (ModuleCat.of K K) K (ModuleCat.of K K) 3 4).mono_g
      ((isZero_singularModuleCohomology_three_punctured X K x).eq_of_src _ _)
  have : Epi (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) 4) :=
    (P.singularCohomology_exact_space (ModuleCat.of K K) K (ModuleCat.of K K) 4).epi_f
      ((isZero_singularModuleCohomology_four_punctured X K x).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Forgetting support identifies top point-pair cohomology with original absolute cohomology. -/
@[expose] def pointCohomologyFourEquiv (K : Type) [CommRing K] (x : X) :
    (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 4 ≃ₗ[K] singularModuleCohomology K 4 X := by
  have := isIso_singularCohomologyπ_point_four X K x
  exact (asIso ((TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularCohomologyπ
    (ModuleCat.of K K) K (ModuleCat.of K K) 4)).toLinearEquiv

/-- The point comparison is the actual relative-to-absolute cohomology map. -/
theorem pointCohomologyFourEquiv_apply (K : Type) [CommRing K] (x : X)
    (a : (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) 4) :
    pointCohomologyFourEquiv X K x a =
      (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularCohomologyπ
        (ModuleCat.of K K) K (ModuleCat.of K K) 4 a := rfl

/-- A mod-two local generator maps to the original globally normalized top class. -/
theorem modTwoLocalGenerator_absolute_eq_topClass
    (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u) (x : X)
    (a : (TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 4)
    (ha : Submodule.span (ZMod 2) (Set.singleton a) = ⊤) :
    pointCohomologyFourEquiv X (ZMod 2) x a = modTwoTopClass X u hu := by
  let e := (pointCohomologyFourEquiv X (ZMod 2) x).trans (modTwoTopEvaluationEquiv X u hu)
  have ha' := (Submodule.span_singleton_eq_top_iff (R := ZMod 2) a).mp ha
  have hgen : Submodule.span (ZMod 2) (Set.singleton (e a)) = ⊤ := by
    apply (Submodule.span_singleton_eq_top_iff (R := ZMod 2) (e a)).mpr
    intro v
    obtain ⟨r, hr⟩ := ha' (e.symm v)
    exact ⟨r, by simpa only [map_smul, e.apply_symm_apply] using congrArg e hr⟩
  have h1 : Submodule.span (ZMod 2) (Set.singleton (1 : ZMod 2)) = ⊤ :=
    (Submodule.span_singleton_eq_top_iff (R := ZMod 2) (1 : ZMod 2)).mpr
      (fun r ↦ ⟨r, by simp⟩)
  have he : e a = 1 := eq_of_span_singleton_eq_top_modTwo hgen h1
  apply (modTwoTopEvaluationEquiv X u hu).injective
  exact he.trans ((modTwoTopEvaluationEquiv X u hu).apply_symm_apply 1).symm

end Smoothability
