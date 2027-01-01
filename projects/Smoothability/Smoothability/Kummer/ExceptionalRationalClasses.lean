/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.ExceptionalIntegralIntersections
public import Smoothability.Kummer.ExceptionalProperties
public import Smoothability.Topology.SingularIntegerCohomologyNaturality

/-! # The rational images of the actual integral exceptional classes -/

public section
noncomputable section

open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Kummer

/-- The rational class retains the actual integral exceptional class. -/
@[expose] def exceptionalRationalClass (i : TorusFixedIndex) :
    singularModuleCohomology ℚ 2 Surface :=
  singularCohomologyIntegerCast ℚ Surface 2 (exceptionalIntegralClass i)

/-- The rational base class retains the original integral projective-line normalization. -/
@[expose] def resolutionBallRationalGenerator : singularModuleCohomology ℚ 2 resolutionBall :=
  singularCohomologyIntegerCast ℚ resolutionBall 2 resolutionBallCohomologyGenerator

theorem exceptionalRationalClass_restrict (i : TorusFixedIndex) :
    singularModuleCohomologyMap ℚ 2 (resolutionPieceInclusion i) (exceptionalRationalClass i) =
      (-2 : ℚ) • resolutionBallRationalGenerator := by
  rw [exceptionalRationalClass, ← singularCohomologyIntegerCast_naturality,
    exceptionalIntegralClass_restrict, map_zsmul]
  exact (Int.cast_smul_eq_zsmul ℚ (-2) resolutionBallRationalGenerator).symm

theorem exceptionalRationalClass_restrict_other (i j : TorusFixedIndex) (hij : i ≠ j) :
    singularModuleCohomologyMap ℚ 2 (resolutionPieceInclusion j)
      (exceptionalRationalClass i) = 0 := by
  rw [exceptionalRationalClass, ← singularCohomologyIntegerCast_naturality,
    exceptionalIntegralClass_restrict_other i j hij, map_zero]

theorem exceptionalRationalClass_restrict_regular (i : TorusFixedIndex) :
    singularModuleCohomologyMap ℚ 2 (OpenGluing.left kummerGluing)
      (exceptionalRationalClass i) = 0 := by
  rw [exceptionalRationalClass, ← singularCohomologyIntegerCast_naturality,
    exceptionalIntegralClass_restrict_regular, map_zero]

/-- Actual global integral and rational exceptional intersection numbers agree. -/
theorem exceptionalRationalClass_intersection (u : integralSingularHomology 4 Surface)
    (i j : TorusFixedIndex) :
    singularModuleIntersection ℚ (integralHomologyRationalMap Surface 4 u)
      (exceptionalRationalClass i) (exceptionalRationalClass j) =
    (singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 Surface u)
      (exceptionalIntegralClass i) (exceptionalIntegralClass j) : ℤ) :=
  singularIntegerCast_intersection ℚ Surface
    (integralSingularHomologyModuleEquiv 4 Surface u) _ _

theorem exceptionalRationalClass_intersection_other (u : integralSingularHomology 4 Surface)
    (i j : TorusFixedIndex) (hij : i ≠ j) :
    singularModuleIntersection ℚ (integralHomologyRationalMap Surface 4 u)
      (exceptionalRationalClass i) (exceptionalRationalClass j) = 0 := by
  rw [exceptionalRationalClass_intersection, exceptionalIntegralClass_intersection_other _ i j hij]
  exact Int.cast_zero

/-- Each original rational exceptional class has square minus two or two. -/
theorem exceptionalRationalClass_self_intersection_unit
    (u : integralSingularHomology 4 Surface) (hu : IsFundamentalClass4 u)
    (i : TorusFixedIndex) :
    singularModuleIntersection ℚ (integralHomologyRationalMap Surface 4 u)
      (exceptionalRationalClass i) (exceptionalRationalClass i) = -2 ∨
    singularModuleIntersection ℚ (integralHomologyRationalMap Surface 4 u)
      (exceptionalRationalClass i) (exceptionalRationalClass i) = 2 := by
  rw [exceptionalRationalClass_intersection]
  rcases exceptionalIntegralClass_self_intersection_unit u hu i with h | h
  · left
    norm_num [h]
  · right
    norm_num [h]

end Smoothability.Kummer
