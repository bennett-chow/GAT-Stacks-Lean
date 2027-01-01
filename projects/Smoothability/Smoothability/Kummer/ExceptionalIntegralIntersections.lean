/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalClassRestrictions

/-! # The actual global integral exceptional intersection numbers -/

public section
noncomputable section

open CategoryTheory Topology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

local instance exceptionalIntegralIntersectionsLinear :
    CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.Algebra.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

/-- Localize the given global class at one actual exceptional sphere. -/
@[expose] def exceptionalSupportedFundamentalClass (k : Type) [CommRing k]
    (u : singularModuleHomology k 4 Surface) (i : TorusFixedIndex) :
    relativeModuleHomology k resolutionLocalPair 4 :=
  (asIso (TopPair.singularHomologyMap (exceptionalSupportExcision i)
    (ModuleCat.of k k) 4)).inv
      ((exceptionalSupportPair i).singularHomologyπ (ModuleCat.of k k) 4 u)

theorem exceptionalSupportedFundamentalClass_map (k : Type) [CommRing k]
    (u : singularModuleHomology k 4 Surface) (i : TorusFixedIndex) :
    TopPair.singularHomologyMap (exceptionalSupportExcision i) (ModuleCat.of k k) 4
      (exceptionalSupportedFundamentalClass k u i) =
    (exceptionalSupportPair i).singularHomologyπ (ModuleCat.of k k) 4 u :=
  (asIso (TopPair.singularHomologyMap (exceptionalSupportExcision i)
    (ModuleCat.of k k) 4)).toLinearEquiv.apply_symm_apply _

/-- Localization through the original embedding retains every local-generator condition. -/
theorem exceptionalSupportedFundamentalClass_local_generator
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i : TorusFixedIndex) (x : resolutionBall) (hx : x ∉ resolutionBallRegular) :
    Function.Bijective (fun z : ℤ => z • TopPair.singularHomologyMap
      (relativeLocalPairMap resolutionLocalPair x
        (by rintro ⟨a, ha⟩; exact hx (ha ▸ a.property))) Rℤ 4
      (exceptionalSupportedFundamentalClass ℤ
        (integralSingularHomologyModuleEquiv 4 Surface u) i)) := by
  have hf : IsOpenEmbedding (TopPair.Hom.fst (exceptionalSupportExcision i)) := by
    rw [exceptionalSupportExcision_fst]
    exact isOpenEmbedding_resolutionPieceInclusion i
  have hy : TopPair.Hom.fst (exceptionalSupportExcision i) x ∉
      Set.range (exceptionalSupportPair i).map := by
    rw [exceptionalSupportExcision_fst]
    rintro ⟨a, ha⟩
    change a.val = resolutionPieceInclusion i x at ha
    exact a.property (ha.symm ▸ ⟨x, hx, rfl⟩)
  let : T1Space (exceptionalSupportPair i).fst := inferInstanceAs (T1Space Surface)
  exact relativeLocalClass_integer_generator (exceptionalSupportExcision i) hf x _ hy 4 _ _
    (exceptionalSupportedFundamentalClass_map ℤ _ i)
    (integralSingularHomologyModuleEquiv_local_generator u hu _)

/-- The supported localization has Thom/base evaluation plus or minus one. -/
theorem exceptionalSupportedThomEvaluation_unit
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i : TorusFixedIndex) :
    resolutionBallThomEvaluation
      (exceptionalSupportedFundamentalClass ℤ
        (integralSingularHomologyModuleEquiv 4 Surface u) i) = 1 ∨
    resolutionBallThomEvaluation
      (exceptionalSupportedFundamentalClass ℤ
        (integralSingularHomologyModuleEquiv 4 Surface u) i) = -1 := by
  rw [resolutionBallThomEvaluation_full]
  apply resolutionThomEvaluation_unit
  apply resolutionBallFullRelativeClass_local_generator
  exact exceptionalSupportedFundamentalClass_local_generator u hu i

/-- The global integral pairing with an exceptional class is the actual supported local pairing. -/
theorem exceptionalIntegralClass_intersection_localization
    (u : singularModuleHomology ℤ 4 Surface) (i : TorusFixedIndex)
    (b : singularModuleCohomology ℤ 2 Surface) :
    singularModuleIntersection ℤ u (exceptionalIntegralClass i) b =
    relativeModuleIntersection ℤ resolutionLocalPair (exceptionalSupportedFundamentalClass ℤ u i)
      resolutionBallThomClass (singularModuleCohomologyMap ℤ 2 (resolutionPieceInclusion i) b) := by
  have h := supportedIntersection_localization ℤ (exceptionalSupportExcision i)
    (exceptionalSupportedFundamentalClass ℤ u i) u
    (exceptionalSupportedFundamentalClass_map ℤ u i) (exceptionalSupportedClass i) b
  rw [exceptionalSupportedClass_restrict, exceptionalSupportExcision_fst] at h
  exact h.symm

/-- Distinct original exceptional classes are integrally orthogonal. -/
theorem exceptionalIntegralClass_intersection_other
    (u : singularModuleHomology ℤ 4 Surface) (i j : TorusFixedIndex) (hij : i ≠ j) :
    singularModuleIntersection ℤ u (exceptionalIntegralClass i)
      (exceptionalIntegralClass j) = 0 := by
  rw [exceptionalIntegralClass_intersection_localization,
    exceptionalIntegralClass_restrict_other j i hij.symm]
  exact (relativeModuleIntersection ℤ resolutionLocalPair
    (exceptionalSupportedFundamentalClass ℤ u i) resolutionBallThomClass).map_zero

/-- The self-pairing is minus twice the actual Thom/base evaluation. -/
theorem exceptionalIntegralClass_self_intersection_eq
    (u : singularModuleHomology ℤ 4 Surface) (i : TorusFixedIndex) :
    singularModuleIntersection ℤ u (exceptionalIntegralClass i) (exceptionalIntegralClass i) =
      (-2 : ℤ) * resolutionBallThomEvaluation (exceptionalSupportedFundamentalClass ℤ u i) := by
  rw [exceptionalIntegralClass_intersection_localization, exceptionalIntegralClass_restrict]
  change relativeModuleEvaluation ℤ resolutionLocalPair 4
    (relativeSingularCup ℤ resolutionLocalPair 2 2 4 rfl resolutionBallThomClass
      ((-2 : ℤ) • resolutionBallCohomologyGenerator)) _ = _
  erw [map_zsmul, map_zsmul, LinearMap.smul_apply]
  rfl

/-- Each actual integral exceptional class has square two or minus two for every global orientation.
The relative signs between distinct components are not asserted here. -/
theorem exceptionalIntegralClass_self_intersection_unit
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i : TorusFixedIndex) :
    singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface u)
      (exceptionalIntegralClass i) (exceptionalIntegralClass i) = -2 ∨
    singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface u)
      (exceptionalIntegralClass i) (exceptionalIntegralClass i) = 2 := by
  rw [exceptionalIntegralClass_self_intersection_eq]
  rcases exceptionalSupportedThomEvaluation_unit u hu i with h | h
  · left
    rw [h, mul_one]
  · right
    rw [h]
    norm_num

end Smoothability.Kummer
