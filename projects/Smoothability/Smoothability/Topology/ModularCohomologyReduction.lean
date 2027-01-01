/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralCoefficientEvaluation
public import Smoothability.Topology.IntegerFunctionalDivision
public import Mathlib.Data.ZMod.Basic

/-! # Surjectivity and the exact kernel of actual modular cohomology reduction -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance modularReductionLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (X : Type) [TopologicalSpace X] (n : ℕ)
  [Projective (singularModuleHomology ℤ n X)]

/-- Actual integral evaluation is bijective when the preceding integral homology is projective. -/
theorem singularIntegralEvaluation_bijective :
    Function.Bijective (singularModuleEvaluation ℤ (n + 1) (X := X)) :=
  (ModuleCat.homLinearEquiv (R := ℤ) (S := ℤ)).bijective.comp
    (singularKronecker_bijective_of_previous_projective (TopCat.of X)
      (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) n)

/-- Every actual modular cohomology class lifts integrally if the homology in this degree
and the preceding degree is projective. -/
theorem singularCohomologyIntegerCast_zmod_surjective (m : ℕ)
    [Module.Projective ℤ (singularModuleHomology ℤ (n + 1) X)] :
    Function.Surjective (singularCohomologyIntegerCast (ZMod m) X (n + 1)) := by
  intro a
  obtain ⟨g, hg⟩ := Module.projective_lifting_property
    (integralCoefficientCast (ZMod m)).hom (integralCoefficientEvaluation (ZMod m) X (n + 1) a)
    (ZMod.intCast_surjective (n := m))
  obtain ⟨b, hb⟩ := (singularIntegralEvaluation_bijective X n).surjective g
  refine ⟨b, (integralCoefficientEvaluation_bijective (ZMod m) X n).injective ?_⟩
  ext c
  rw [integralCoefficientEvaluation_integerCast, hb]
  exact LinearMap.congr_fun hg c

/-- The kernel of actual reduction modulo `m` consists exactly of `m` times the integral
cohomology group. Only the preceding homology needs to be projective for this assertion. -/
theorem singularCohomologyIntegerCast_zmod_eq_zero_iff (m : ℕ)
    (a : singularModuleCohomology ℤ (n + 1) X) :
    singularCohomologyIntegerCast (ZMod m) X (n + 1) a = 0 ↔
      ∃ b : singularModuleCohomology ℤ (n + 1) X, a = (m : ℤ) • b := by
  constructor
  · intro ha
    have hf (c : singularModuleHomology ℤ (n + 1) X) :
        (m : ℤ) ∣ singularModuleEvaluation ℤ (n + 1) a c := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      change (Int.castRingHom (ZMod m)) (singularModuleEvaluation ℤ (n + 1) a c) = 0
      rw [← integralCoefficientEvaluation_integerCast (ZMod m) X, ha, map_zero,
        LinearMap.zero_apply]
    obtain ⟨g, hg⟩ := integerFunctional_divisible (m : ℤ)
      (singularModuleEvaluation ℤ (n + 1) a) hf
    obtain ⟨b, hb⟩ := (singularIntegralEvaluation_bijective X n).surjective g
    refine ⟨b, (singularIntegralEvaluation_bijective X n).injective ?_⟩
    rw [map_zsmul, hb]
    exact hg
  · rintro ⟨b, rfl⟩
    apply (integralCoefficientEvaluation_bijective (ZMod m) X n).injective
    ext c
    rw [integralCoefficientEvaluation_integerCast, map_zero, LinearMap.zero_apply]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr
    rw [map_zsmul, LinearMap.smul_apply]
    exact dvd_mul_right _ _

end Smoothability
