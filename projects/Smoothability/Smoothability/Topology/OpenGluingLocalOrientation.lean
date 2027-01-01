/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeLocalOrientation

/-! # The original global orientation induces local generators on both gluing pieces -/

public section
noncomputable section

open CategoryTheory Topology TopologicalSpace
open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.OpenGluing

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {U : Opens X} {V : Opens Y} (e : U ≃ₜ V)

/-- A point of the left piece outside the overlap is absent from the right image. -/
theorem left_not_mem_range_right (x : X) (hx : x ∉ U) : left e x ∉ Set.range (right e) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, hz, _⟩ := (left_eq_right_iff e x y).mp hy.symm
  exact hx (hz ▸ z.property)

/-- A point of the right piece outside the overlap is absent from the left image. -/
theorem right_not_mem_range_left (y : Y) (hy : y ∉ V) : right e y ∉ Set.range (left e) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, _, hz⟩ := (left_eq_right_iff e x y).mp hx
  exact hy (hz ▸ (e z).property)

/-- The map from the original left relative pair to the local pair at a point in its core. -/
@[expose] def leftRelativeLocalMap (x : X) (hx : x ∉ U) :
    leftRelativePair U ⟶ TopPair.ofSubset (X := TopCat.of X) ({x}ᶜ : Set X) :=
  relativeLocalPairMap (leftRelativePair U) x
    (by rintro ⟨a, ha⟩; exact hx (ha ▸ a.property))

/-- The map from the original right relative pair to the local pair at a point in its core. -/
@[expose] def rightRelativeLocalMap (y : Y) (hy : y ∉ V) :
    rightRelativePair V ⟶ TopPair.ofSubset (X := TopCat.of Y) ({y}ᶜ : Set Y) :=
  relativeLocalPairMap (rightRelativePair V) y
    (by rintro ⟨a, ha⟩; exact hy (ha ▸ a.property))

variable [T1Space (OpenGluing e)]

/-- The actual integral inverse-excision class induces the original local generator on the left.
The only orientation premise is the project's original local-generator fundamental class. -/
theorem leftRelativeClass_local_generator
    (u : integralSingularHomology 4 (OpenGluing e)) (hu : IsFundamentalClass4 u)
    (x : X) (hx : x ∉ U) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (leftRelativeLocalMap x hx) (ModuleCat.of ℤ ℤ) 4
        (leftRelativeClass e ℤ 4 (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u))) := by
  let : T1Space (relativeToRight e).fst := inferInstanceAs (T1Space (OpenGluing e))
  exact relativeLocalClass_integer_generator (leftExcisionMap e) (isOpenEmbedding_left e) x
    (by rintro ⟨a, ha⟩; exact hx (ha ▸ a.property))
    (left_not_mem_range_right e x hx) 4
    (leftRelativeClass e ℤ 4 (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u))
    (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u)
    (leftRelativeClass_map e ℤ 4 (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u))
    (integralSingularHomologyModuleEquiv_local_generator u hu (left e x))

/-- The actual integral inverse-excision class induces the original local generator on the right. -/
theorem rightRelativeClass_local_generator
    (u : integralSingularHomology 4 (OpenGluing e)) (hu : IsFundamentalClass4 u)
    (y : Y) (hy : y ∉ V) :
    Function.Bijective (fun z : ℤ => z •
      TopPair.singularHomologyMap (rightRelativeLocalMap y hy) (ModuleCat.of ℤ ℤ) 4
        (rightRelativeClass e ℤ 4 (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u))) := by
  let : T1Space (relativeToLeft e).fst := inferInstanceAs (T1Space (OpenGluing e))
  exact relativeLocalClass_integer_generator (rightExcisionMap e) (isOpenEmbedding_right e) y
    (by rintro ⟨a, ha⟩; exact hy (ha ▸ a.property))
    (right_not_mem_range_left e y hy) 4
    (rightRelativeClass e ℤ 4 (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u))
    (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u)
    (rightRelativeClass_map e ℤ 4 (integralSingularHomologyModuleEquiv 4 (OpenGluing e) u))
    (integralSingularHomologyModuleEquiv_local_generator u hu (right e y))

end Smoothability.OpenGluing
