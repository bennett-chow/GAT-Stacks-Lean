/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CohomologicalWuTwo
public import Smoothability.Topology.FourManifoldTopEvaluation

/-! # The Wu identity as an equality of actual top-degree cup classes

The defining scalar pairing identity is promoted to an equality in the original singular
cohomology group. The evaluation uses the coefficient image of the original fundamental class.
This does not identify the cohomological Wu class with a tangent-bundle obstruction.
-/

public section
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace Model4 X] [SimplyConnectedSpace X]
  (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

/-- Evaluation of the actual cup product in the normalized top coordinate is precisely the
original mod-two intersection pairing on the coefficient image of the fundamental class. -/
theorem modTwoTopEvaluationEquiv_cup (a b : singularModuleCohomology (ZMod 2) 2 X) :
    modTwoTopEvaluationEquiv X u hu (singularModuleCup (ZMod 2) 2 2 4 rfl a b) =
      modTwoIntersection u a b := by
  rw [modTwoTopEvaluationEquiv_singularEvaluation, singularModuleIntersection_apply]

/-- Every middle-dimensional cup product equals its actual intersection number times the
orientation-independent normalized top class. -/
theorem modTwoCup_eq_intersection_smul_top (a b : singularModuleCohomology (ZMod 2) 2 X) :
    singularModuleCup (ZMod 2) 2 2 4 rfl a b =
      modTwoIntersection u a b • modTwoTopClass X u hu := by
  apply (modTwoTopEvaluationEquiv X u hu).injective
  rw [modTwoTopEvaluationEquiv_cup, map_smul, modTwoTopEvaluationEquiv_apply,
    modTwoTopClass_evaluation]
  exact (mul_one _).symm

/-- The defining Wu equation is an equality of actual cup classes, before evaluation. -/
theorem cohomologicalWuTwo_cup (a : singularModuleCohomology (ZMod 2) 2 X) :
    singularModuleCup (ZMod 2) 2 2 4 rfl (cohomologicalWuTwo u hu) a =
      singularModuleCup (ZMod 2) 2 2 4 rfl a a := by
  apply (modTwoTopEvaluationEquiv X u hu).injective
  rw [modTwoTopEvaluationEquiv_cup, modTwoTopEvaluationEquiv_cup]
  exact cohomologicalWuTwo_pairing u hu a

/-- The top-degree cup equation uniquely characterizes the actual cohomological Wu class. -/
theorem cohomologicalWuTwo_eq_iff_cup (w : singularModuleCohomology (ZMod 2) 2 X) :
    w = cohomologicalWuTwo u hu ↔
      ∀ a : singularModuleCohomology (ZMod 2) 2 X,
        singularModuleCup (ZMod 2) 2 2 4 rfl w a =
          singularModuleCup (ZMod 2) 2 2 4 rfl a a := by
  constructor
  · rintro rfl
    exact cohomologicalWuTwo_cup u hu
  · intro h
    apply (cohomologicalWuTwo_eq_iff u hu w).mpr
    intro a
    simpa only [modTwoTopEvaluationEquiv_cup] using
      congrArg (modTwoTopEvaluationEquiv X u hu) (h a)

include hu in
/-- Whole-lattice evenness is equivalent to vanishing of every actual mod-two cup square. -/
theorem integralIntersection_even_iff_modTwo_cup_square_zero :
    (∀ a : IntegralH2 X, Even (intersectionForm u a a)) ↔
      ∀ a : singularModuleCohomology (ZMod 2) 2 X,
        singularModuleCup (ZMod 2) 2 2 4 rfl a a = 0 := by
  rw [integralIntersection_even_iff_modTwo_diagonal_zero u hu]
  constructor
  · intro h a
    rw [modTwoCup_eq_intersection_smul_top u hu, h a, zero_smul]
  · intro h a
    simpa only [modTwoTopEvaluationEquiv_cup, map_zero] using
      congrArg (modTwoTopEvaluationEquiv X u hu) (h a)

end Smoothability
