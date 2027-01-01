/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerEvaluation
public import Smoothability.Topology.HomologyBaseChange
public import Smoothability.Topology.UnorientedInvariants
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The rationalized integral intersection form on actual rational cohomology -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped TensorProduct

namespace Smoothability

variable (X : Type) [TopologicalSpace X]

/-- The original integral cohomology class with its coefficients changed to rationals. -/
@[expose] def integralCohomologyRationalMap (n : ℕ) :
    integralSingularCohomology n X →ₗ[ℤ] singularModuleCohomology ℚ n X :=
  intLinearMapOfAdd ((singularCohomologyIntegerCast ℚ X n).comp
    (integralSingularCohomologyModuleEquiv X n).toAddMonoidHom)

/-- The original integral homology class with its coefficients changed to rationals. -/
@[expose] def integralHomologyRationalMap (n : ℕ) :
    integralSingularHomology n X →+ singularModuleHomology ℚ n X :=
  (singularHomologyIntegerCast ℚ X n).comp
    (integralSingularHomologyModuleEquiv n X).toAddMonoidHom

/-- Extend the actual integral coefficient map linearly over the rational numbers. -/
@[expose] def integralH2RationalLinearMap :
    ℚ ⊗[ℤ] IntegralH2 X →ₗ[ℚ] singularModuleCohomology ℚ 2 X :=
  (integralCohomologyRationalMap X 2).liftBaseChange ℚ

/-- The coefficient map preserves the original integral intersection values. -/
theorem integralCohomologyRationalMap_intersection (u : integralSingularHomology 4 X)
    (a b : IntegralH2 X) :
    singularModuleIntersection ℚ (integralHomologyRationalMap X 4 u)
      (integralCohomologyRationalMap X 2 a) (integralCohomologyRationalMap X 2 b) =
    algebraMap ℤ ℚ (intersectionForm u a b) := by
  change singularModuleIntersection ℚ
    (singularHomologyIntegerCast ℚ X 4 (integralSingularHomologyModuleEquiv 4 X u))
    (singularCohomologyIntegerCast ℚ X 2 (integralSingularCohomologyModuleEquiv X 2 a))
    (singularCohomologyIntegerCast ℚ X 2 (integralSingularCohomologyModuleEquiv X 2 b)) = _
  rw [singularIntegerCast_intersection, integralIntersection_eq_cup]
  rfl

/-- The actual rational coefficient map preserves the scalar extension of the original form. -/
theorem integralH2RationalLinearMap_pairing (u : integralSingularHomology 4 X)
    (a b : ℚ ⊗[ℤ] IntegralH2 X) :
    singularModuleIntersection ℚ (integralHomologyRationalMap X 4 u)
      (integralH2RationalLinearMap X a) (integralH2RationalLinearMap X b) =
    (intersectionForm u).baseChange ℚ a b :=
  (intersectionForm u).liftBaseChange
    (singularModuleIntersection ℚ (integralHomologyRationalMap X 4 u))
    (integralCohomologyRationalMap_intersection X u) a b

variable [T2Space X] [CompactSpace X] [ChartedSpace Model4 X] [SimplyConnectedSpace X]
variable (u : integralSingularHomology 4 X) (hu : IsFundamentalClass4 u)
include u hu

/-- Nondegeneracy of the actual integral pairing makes rational coefficient change injective. -/
theorem integralH2RationalLinearMap_injective :
    Function.Injective (integralH2RationalLinearMap X) := by
  have hP := intersectionForm_isPerfPair u hu
  have hN : (intersectionForm u).Nondegenerate :=
    ⟨LinearMap.IsPerfPair.separatingLeft hP, LinearMap.IsPerfPair.separatingRight hP⟩
  have hQ := hN.baseChange_of_isLocalization ℚ (nonZeroDivisors ℤ)
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply hQ.1 a
  intro b
  rw [← integralH2RationalLinearMap_pairing X u, ha, map_zero, LinearMap.zero_apply]

/-- The actual rational cohomology has the same dimension as the rationalized integral lattice. -/
theorem integralH2Rational_finrank :
    Module.finrank ℚ (ℚ ⊗[ℤ] IntegralH2 X) =
      Module.finrank ℚ (singularModuleCohomology ℚ 2 X) := by
  let : Module.Free ℤ (IntegralH2 X) := integralH2_free u hu
  let e := (capTwoEquiv u hu).trans (integralSingularHomologyModuleEquiv 2 X)
  let : Module.Free ℤ (singularModuleHomology ℤ 2 X) := Module.Free.of_equiv e
  rw [Module.finrank_baseChange, singularModuleCohomology_finrank,
    singularHomology_rational_finrank]
  exact e.finrank_eq

omit [SimplyConnectedSpace X] in
/-- Finite integral duality gives finite-dimensional actual rational middle cohomology. -/
theorem rationalCohomologyTwo_finite :
    Module.Finite ℚ (singularModuleCohomology ℚ 2 X) := by
  let : Module.Finite ℤ (IntegralH2 X) := integralH2_finite u hu
  let e := (capTwoEquiv u hu).trans (integralSingularHomologyModuleEquiv 2 X)
  let : Module.Finite ℤ (singularModuleHomology ℤ 2 X) := Module.Finite.equiv e
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  let : Module.Finite ℚ (singularModuleHomology ℚ 2 X) :=
    Module.Finite.equiv (singularHomologyBaseChangeIso ℤ ℚ 2 X).toLinearEquiv
  infer_instance

/-- The original coefficient map induces a bijection on rationalized middle cohomology. -/
theorem integralH2RationalLinearMap_bijective :
    Function.Bijective (integralH2RationalLinearMap X) := by
  let : Module.Finite ℤ (IntegralH2 X) := integralH2_finite u hu
  let : Module.Finite ℚ (singularModuleCohomology ℚ 2 X) := rationalCohomologyTwo_finite X u hu
  have hi := integralH2RationalLinearMap_injective X u hu
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (integralH2Rational_finrank X u hu)).mp hi⟩

/-- A natural isometry from the actual integral intersection form after scalar extension to
cup evaluation on the actual rational cohomology and the original rationalized fundamental class. -/
@[expose] def rationalIntersectionCupIsometry :
    ((intersectionForm u).baseChange ℚ).IsometryEquiv
      (singularModuleIntersection ℚ (integralHomologyRationalMap X 4 u)) where
  toLinearEquiv := LinearEquiv.ofBijective (integralH2RationalLinearMap X)
    (integralH2RationalLinearMap_bijective X u hu)
  map_app' := integralH2RationalLinearMap_pairing X u

end Smoothability
