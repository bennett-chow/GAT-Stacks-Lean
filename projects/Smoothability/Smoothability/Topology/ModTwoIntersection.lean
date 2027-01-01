/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModTwoFourManifoldCohomology
public import Smoothability.Topology.ModTwoPerfectReduction

/-! # The perfect actual mod-two intersection pairing -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- The actual degree-two cup pairing on the coefficient image of the original fundamental
class, with coefficients in the two-element field. -/
abbrev modTwoIntersection : LinearMap.BilinForm (ZMod 2)
    (singularModuleCohomology (ZMod 2) 2 X) :=
  singularModuleIntersection (ZMod 2) (integralHomologyModTwoMap X 4 u)

include hu

/-- Symmetry concerns all actual mod-two classes, using integral lifts and the original form. -/
theorem modTwoIntersection_isSymm : (modTwoIntersection u).IsSymm := by
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := integralCohomologyModTwoMap_two_surjective X u hu a
  obtain ⟨b, rfl⟩ := integralCohomologyModTwoMap_two_surjective X u hu b
  rw [integralCohomologyModTwoMap_intersection, integralCohomologyModTwoMap_intersection,
    (intersectionForm_isSymm u).eq a b]

/-- Every mod-two class is detected by actual intersection with another class. -/
theorem modTwoIntersection_separatingLeft : (modTwoIntersection u).SeparatingLeft := by
  let := intersectionForm_isPerfPair u hu
  exact modTwoReduction_separatingLeft (intersectionForm u) (modTwoIntersection u)
    (integralCohomologyModTwoMap X 2) (integralCohomologyModTwoMap_two_surjective X u hu)
    (integralCohomologyModTwoMap_two_eq_zero_iff X)
    (integralCohomologyModTwoMap_intersection X u)

/-- Every functional on actual mod-two middle cohomology is intersection with a class. -/
theorem modTwoIntersection_surjective : Function.Surjective (modTwoIntersection u) := by
  let := intersectionForm_isPerfPair u hu
  let := integralH2_free u hu
  exact modTwoReduction_surjective (intersectionForm u) (modTwoIntersection u)
    (integralCohomologyModTwoMap X 2) (integralCohomologyModTwoMap_two_surjective X u hu)
    (integralCohomologyModTwoMap_intersection X u)

/-- The actual mod-two middle intersection pairing is perfect in both arguments. -/
theorem modTwoIntersection_isPerfPair : (modTwoIntersection u).IsPerfPair := by
  have hi : Function.Injective (modTwoIntersection u) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply modTwoIntersection_separatingLeft u hu
    intro c
    rw [map_sub, LinearMap.sub_apply, hab, sub_self]
  have hb : Function.Bijective (modTwoIntersection u) :=
    ⟨hi, modTwoIntersection_surjective u hu⟩
  refine ⟨hb, ?_⟩
  have hf : LinearMap.flip (modTwoIntersection u) = modTwoIntersection u := by
    ext a b
    exact (modTwoIntersection_isSymm u hu).eq b a
  rw [hf]
  exact hb

/-- Evenness of the whole integral form is equivalent to vanishing of every actual mod-two
self-intersection, with no sublattice or generating-family hypothesis. -/
theorem integralIntersection_even_iff_modTwo_diagonal_zero :
    (∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
      ∀ a : singularModuleCohomology (ZMod 2) 2 X, modTwoIntersection u a a = 0 := by
  constructor
  · intro h a
    obtain ⟨a, rfl⟩ := integralCohomologyModTwoMap_two_surjective X u hu a
    rw [integralCohomologyModTwoMap_intersection]
    exact (h a).intCast_zmod_two
  · intro h a
    apply ZMod.intCast_eq_zero_iff_even.mp
    rw [← integralCohomologyModTwoMap_intersection X u]
    exact h _

end Smoothability
