/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModularCohomologyReduction
public import Smoothability.Topology.RationalIntersection

/-! # Actual mod-two degree-two cohomology of closed simply connected four-manifolds -/

public section
noncomputable section

open CategoryTheory DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable (X : Type) [TopologicalSpace X]

/-- Actual first integral homology vanishes for a simply connected space. -/
theorem singularModuleHomologyOne_subsingleton [SimplyConnectedSpace X] :
    Subsingleton (singularModuleHomology ℤ 1 X) := by
  let : Subsingleton (integralSingularHomology 1 X) :=
    ⟨fun a b => (integralHomology_one_eq_zero a).trans (integralHomology_one_eq_zero b).symm⟩
  exact (integralSingularHomologyModuleEquiv 1 X).surjective.subsingleton

/-- The zero first integral homology object is projective. -/
theorem singularModuleHomologyOne_projective [SimplyConnectedSpace X] :
    Projective (singularModuleHomology ℤ 1 X) := by
  let := singularModuleHomologyOne_subsingleton X
  exact (ModuleCat.isZero_of_subsingleton (singularModuleHomology ℤ 1 X)).projective

/-- Reduction of the original integral singular cohomology into actual mod-two cohomology. -/
@[expose] def integralCohomologyModTwoMap (n : ℕ) :
    integralSingularCohomology n X →+ singularModuleCohomology (ZMod 2) n X :=
  (singularCohomologyIntegerCast (ZMod 2) X n).comp
    (integralSingularCohomologyModuleEquiv X n).toAddMonoidHom

/-- Reduction of the original integral homology into actual mod-two homology. -/
@[expose] def integralHomologyModTwoMap (n : ℕ) :
    integralSingularHomology n X →+ singularModuleHomology (ZMod 2) n X :=
  (singularHomologyIntegerCast (ZMod 2) X n).comp
    (integralSingularHomologyModuleEquiv n X).toAddMonoidHom

/-- The original mod-two pairing is the coefficient image of the original integral pairing. -/
theorem integralCohomologyModTwoMap_intersection (u : integralSingularHomology 4 X)
    (a b : IntegralH2 X) :
    singularModuleIntersection (ZMod 2) (integralHomologyModTwoMap X 4 u)
      (integralCohomologyModTwoMap X 2 a) (integralCohomologyModTwoMap X 2 b) =
      (intersectionForm u a b : ZMod 2) := by
  change singularModuleIntersection (ZMod 2)
    (singularHomologyIntegerCast (ZMod 2) X 4 (integralSingularHomologyModuleEquiv 4 X u))
    (singularCohomologyIntegerCast (ZMod 2) X 2 (integralSingularCohomologyModuleEquiv X 2 a))
    (singularCohomologyIntegerCast (ZMod 2) X 2 (integralSingularCohomologyModuleEquiv X 2 b)) = _
  rw [singularIntegerCast_intersection, integralIntersection_eq_cup]
  rfl

variable [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)

include u hu in
/-- Integral middle homology is free, hence projective, by actual cap duality. -/
theorem singularModuleHomologyTwo_projective :
    Module.Projective ℤ (singularModuleHomology ℤ 2 X) := by
  let : Module.Free ℤ (IntegralH2 X) := integralH2_free u hu
  let e := (capTwoEquiv u hu).trans (integralSingularHomologyModuleEquiv 2 X)
  let : Module.Free ℤ (singularModuleHomology ℤ 2 X) := Module.Free.of_equiv e
  infer_instance

include u hu in
/-- Every actual mod-two middle cohomology class has an integral lift. -/
theorem integralCohomologyModTwoMap_two_surjective :
    Function.Surjective (integralCohomologyModTwoMap X 2) := by
  let := singularModuleHomologyOne_projective X
  let := singularModuleHomologyTwo_projective X u hu
  exact (singularCohomologyIntegerCast_zmod_surjective X 1 2).comp
    (integralSingularCohomologyModuleEquiv X 2).surjective

omit [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] in
/-- The exact kernel is twice the entire original integral cohomology group. -/
theorem integralCohomologyModTwoMap_two_eq_zero_iff (a : IntegralH2 X) :
    integralCohomologyModTwoMap X 2 a = 0 ↔ ∃ b : IntegralH2 X, a = (2 : ℤ) • b := by
  let := singularModuleHomologyOne_projective X
  rw [integralCohomologyModTwoMap, AddMonoidHom.comp_apply,
    singularCohomologyIntegerCast_zmod_eq_zero_iff X 1 2]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(integralSingularCohomologyModuleEquiv X 2).symm b,
      (integralSingularCohomologyModuleEquiv X 2).injective ?_⟩
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact hb
  · rintro ⟨b, rfl⟩
    exact ⟨integralSingularCohomologyModuleEquiv X 2 b, map_zsmul _ _ _⟩

end Smoothability
