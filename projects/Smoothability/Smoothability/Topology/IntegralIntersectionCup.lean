/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralCupComparison
public import Smoothability.Topology.IntegralCohomologyEvaluation
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-! # Actual integral intersection forms agree with ordinary cup evaluation -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

local instance integralIntersectionComparisonLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (X : Type) [TopologicalSpace X]

/-- Cup evaluation after the actual coefficient comparison, on original representatives. -/
theorem integralCohomologyComparison_cup_cycles (p q : ℕ)
    (φ : (integralSingularCochains X).cycles p)
    (ψ : (integralSingularCochains X).cycles q)
    (c : (integralSingularChains X).cycles (p + q)) :
    singularModuleEvaluation ℤ (p + q)
      (singularModuleCup ℤ p q (p + q) rfl
        (integralSingularCohomologyModuleEquiv X p ((integralSingularCochains X).homologyπ p φ))
        (integralSingularCohomologyModuleEquiv X q ((integralSingularCochains X).homologyπ q ψ)))
      (integralSingularHomologyModuleEquiv (p + q) X
        ((integralSingularChains X).homologyπ (p + q) c)) =
      ((show integralSingularCochain q X from (integralSingularCochains X).iCycles q ψ)
        (integralSingularCapProduct p q
          (show integralSingularCochain p X from (integralSingularCochains X).iCycles p φ)
          ((integralSingularChains X).iCycles (p + q) c))).down := by
  rw [integralSingularCohomologyModuleEquiv_homologyπ,
    integralSingularCohomologyModuleEquiv_homologyπ,
    integralSingularHomologyModuleEquiv_homologyπ, singularModuleCup_evaluation_homologyπ,
    integralSingularCochainsModuleIso_cycles, integralSingularCochainsModuleIso_cycles,
    integralSingularChainsModuleIso_cycles]
  exact integralModuleCupCochain_cap X p q _ _ _

/-- The ordinary cup product evaluated on an actual cycle class agrees with the original cap
evaluation, in all degrees and without manifold or orientation hypotheses. -/
theorem integralCohomologyComparison_cup_cap (p q : ℕ)
    (a : integralSingularCohomology p X) (b : integralSingularCohomology q X)
    (c : integralSingularHomology (p + q) X) :
    singularModuleEvaluation ℤ (p + q)
      (singularModuleCup ℤ p q (p + q) rfl
        (integralSingularCohomologyModuleEquiv X p a)
        (integralSingularCohomologyModuleEquiv X q b))
      (integralSingularHomologyModuleEquiv (p + q) X c) =
        capEvaluation q b (integralSingularCohomologyCapProduct p q a c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc p) a
  obtain ⟨ψ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc q) b
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc (p + q)) c
  rw [integralSingularCohomologyCapProduct_class, capEvaluation_class]
  erw [integralSingularCapCycleMap_apply]
  have h := integralCohomologyComparison_cup_cycles X p q
    (((integralSingularCochains X).sc p).moduleCatCyclesIso.inv φ)
    (((integralSingularCochains X).sc q).moduleCatCyclesIso.inv ψ)
    (((integralSingularChains X).sc (p + q)).moduleCatCyclesIso.inv z)
  have hφ := ConcreteCategory.congr_hom
    ((integralSingularCochains X).sc p).moduleCatCyclesIso_inv_iCycles φ
  have hψ := ConcreteCategory.congr_hom
    ((integralSingularCochains X).sc q).moduleCatCyclesIso_inv_iCycles ψ
  have hz := ConcreteCategory.congr_hom
    ((integralSingularChains X).sc (p + q)).moduleCatCyclesIso_inv_iCycles z
  change (integralSingularCochains X).iCycles p
    (((integralSingularCochains X).sc p).moduleCatCyclesIso.inv φ) = φ.val at hφ
  change (integralSingularCochains X).iCycles q
    (((integralSingularCochains X).sc q).moduleCatCyclesIso.inv ψ) = ψ.val at hψ
  change (integralSingularChains X).iCycles (p + q)
    (((integralSingularChains X).sc (p + q)).moduleCatCyclesIso.inv z) = z.val at hz
  rw [hφ, hψ, hz] at h
  exact h

/-- The actual integral intersection form is ordinary cup evaluation under the proved comparison. -/
theorem integralIntersection_eq_cup (u : integralSingularHomology 4 X)
    (a b : IntegralH2 X) :
    singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 X u)
      (integralSingularCohomologyModuleEquiv X 2 a)
      (integralSingularCohomologyModuleEquiv X 2 b) = intersectionForm u a b :=
  integralCohomologyComparison_cup_cap X 2 2 a b u

/-- A natural integral bilinear isometry to ordinary singular cup evaluation. -/
@[expose] def integralIntersectionCupIsometry (u : integralSingularHomology 4 X) :
    (intersectionForm u).IsometryEquiv
      (singularModuleIntersection ℤ (integralSingularHomologyModuleEquiv 4 X u)) where
  toLinearEquiv := integralSingularCohomologyModuleEquiv X 2
  map_app' a b := integralIntersection_eq_cup X u a b

end Smoothability
