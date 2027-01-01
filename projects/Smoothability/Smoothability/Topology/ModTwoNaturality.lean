/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CohomologicalWuTwo
public import Smoothability.Topology.SingularIntegerHomologyNaturality
public import Smoothability.Topology.ModuleIntersectionNaturality
public import Smoothability.Topology.ModuleCohomologyHomeomorph

/-! # Naturality and orientation independence of the actual mod-two pairing -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Mod-two cohomology reduction commutes with actual pullback. -/
theorem integralCohomologyModTwoMap_naturality (f : C(X, Y)) (n : ℕ)
    (a : integralSingularCohomology n Y) :
    integralCohomologyModTwoMap X n (integralSingularCohomologyMap n f a) =
      singularModuleCohomologyMap (ZMod 2) n f (integralCohomologyModTwoMap Y n a) := by
  change singularCohomologyIntegerCast (ZMod 2) X n
    (integralSingularCohomologyModuleEquiv X n (integralSingularCohomologyMap n f a)) = _
  rw [integralSingularCohomologyModuleEquiv_naturality, singularCohomologyIntegerCast_naturality]
  rfl

/-- Mod-two homology reduction commutes with actual pushforward. -/
theorem integralHomologyModTwoMap_naturality (f : C(X, Y)) (n : ℕ)
    (a : integralSingularHomology n X) :
    integralHomologyModTwoMap Y n (integralSingularHomologyMap n f a) =
      singularModuleHomologyMap (ZMod 2) n f (integralHomologyModTwoMap X n a) := by
  change singularHomologyIntegerCast (ZMod 2) Y n
    (integralSingularHomologyModuleEquiv n Y (integralSingularHomologyMap n f a)) = _
  rw [integralSingularHomologyModuleEquiv_naturality, singularHomologyIntegerCast_naturality]
  rfl

/-- Actual mod-two intersections transform by the original pushforward of the integer class. -/
theorem modTwoIntersection_naturality (f : C(X, Y)) (u : integralSingularHomology 4 X)
    (a b : singularModuleCohomology (ZMod 2) 2 Y) :
    modTwoIntersection u (singularModuleCohomologyMap (ZMod 2) 2 f a)
      (singularModuleCohomologyMap (ZMod 2) 2 f b) =
      modTwoIntersection (integralSingularHomologyMap 4 f u) a b := by
  rw [modTwoIntersection, singularModuleIntersection_naturality,
    ← integralHomologyModTwoMap_naturality]

/-- Reversing the original integral orientation leaves the entire mod-two pairing unchanged. -/
theorem modTwoIntersection_neg (u : integralSingularHomology 4 X) :
    modTwoIntersection (-u) = modTwoIntersection u := by
  ext a b
  change singularModuleEvaluation (ZMod 2) 4 (singularModuleCup (ZMod 2) 2 2 4 rfl a b)
      (integralHomologyModTwoMap X 4 (-u)) = _
  rw [map_neg, map_neg, CharTwo.neg_eq]
  rfl

end Smoothability
