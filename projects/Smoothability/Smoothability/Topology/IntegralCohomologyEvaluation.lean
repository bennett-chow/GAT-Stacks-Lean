/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralCohomologyCoefficients
public import Smoothability.Topology.ModuleCupEvaluation
public import IndexTheory.Donaldson.IntegralEvaluation

/-! # Evaluation retained by the actual integral cochain comparison -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

local instance integralEvaluationComparisonLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (X : Type) [TopologicalSpace X]

/-- The integral cohomology comparison acts on the original cocycle class. -/
theorem integralSingularCohomologyModuleEquiv_homologyπ (n : ℕ)
    (φ : (integralSingularCochains X).cycles n) :
    integralSingularCohomologyModuleEquiv X n ((integralSingularCochains X).homologyπ n φ) =
      ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ)).homologyπ n
        (HomologicalComplex.cyclesMap (integralSingularCochainsModuleIso X).hom n φ) :=
  (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (integralSingularCochainsModuleIso X).hom n) φ)

/-- The integral homology comparison acts on the original cycle class. -/
theorem integralSingularHomologyModuleEquiv_homologyπ (n : ℕ)
    (c : (integralSingularChains X).cycles n) :
    integralSingularHomologyModuleEquiv n X ((integralSingularChains X).homologyπ n c) =
      ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).homologyπ n
        (HomologicalComplex.cyclesMap (integralSingularChainsModuleIso X).hom n c) :=
  (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (integralSingularChainsModuleIso X).hom n) c)

/-- The representative cochain after comparison is the same explicitly converted cochain. -/
theorem integralSingularCochainsModuleIso_cycles (n : ℕ)
    (φ : (integralSingularCochains X).cycles n) :
    ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ)).iCycles n
      (HomologicalComplex.cyclesMap (integralSingularCochainsModuleIso X).hom n φ) =
        integralSingularCochainModuleEquiv X n
          (show integralSingularCochain n X from (integralSingularCochains X).iCycles n φ) := by
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (integralSingularCochainsModuleIso X).hom n) φ

/-- The representative chain after comparison is the same explicitly converted chain. -/
theorem integralSingularChainsModuleIso_cycles (n : ℕ)
    (c : (integralSingularChains X).cycles n) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).iCycles n
      (HomologicalComplex.cyclesMap (integralSingularChainsModuleIso X).hom n c) =
        (integralSingularChainsModuleIso X).hom.f n ((integralSingularChains X).iCycles n c) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (integralSingularChainsModuleIso X).hom n) c

/-- Kronecker evaluation agrees on the original integral representatives. -/
theorem integralCohomologyComparison_evaluation_cycles (n : ℕ)
    (φ : (integralSingularCochains X).cycles n)
    (c : (integralSingularChains X).cycles n) :
    singularModuleEvaluation ℤ n
      (integralSingularCohomologyModuleEquiv X n ((integralSingularCochains X).homologyπ n φ))
      (integralSingularHomologyModuleEquiv n X ((integralSingularChains X).homologyπ n c)) =
        ((show integralSingularCochain n X from (integralSingularCochains X).iCycles n φ)
          ((integralSingularChains X).iCycles n c)).down := by
  rw [integralSingularCohomologyModuleEquiv_homologyπ,
    integralSingularHomologyModuleEquiv_homologyπ, singularModuleEvaluation_homologyπ,
    integralSingularCochainsModuleIso_cycles, integralSingularChainsModuleIso_cycles]
  rw [integralSingularCochainModuleEquiv_apply]
  have h := ((HomologicalComplex.eval _ _ n).mapIso
    (integralSingularChainsModuleIso X)).toLinearEquiv.symm_apply_apply
      ((integralSingularChains X).iCycles n c)
  exact congrArg (fun c =>
    ((show integralSingularCochain n X from (integralSingularCochains X).iCycles n φ) c).down) h

/-- The comparison preserves the normalized evaluation already used by the intersection form. -/
theorem integralCohomologyComparison_evaluation (n : ℕ)
    (a : integralSingularCohomology n X) (c : integralSingularHomology n X) :
    singularModuleEvaluation ℤ n (integralSingularCohomologyModuleEquiv X n a)
      (integralSingularHomologyModuleEquiv n X c) = capEvaluation n a c := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc n) a
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc n) c
  rw [capEvaluation_class]
  have h := integralCohomologyComparison_evaluation_cycles X n
    (((integralSingularCochains X).sc n).moduleCatCyclesIso.inv φ)
    (((integralSingularChains X).sc n).moduleCatCyclesIso.inv z)
  have hφ := ConcreteCategory.congr_hom
    ((integralSingularCochains X).sc n).moduleCatCyclesIso_inv_iCycles φ
  have hz := ConcreteCategory.congr_hom
    ((integralSingularChains X).sc n).moduleCatCyclesIso_inv_iCycles z
  change (integralSingularCochains X).iCycles n
    (((integralSingularCochains X).sc n).moduleCatCyclesIso.inv φ) = φ.val at hφ
  change (integralSingularChains X).iCycles n
    (((integralSingularChains X).sc n).moduleCatCyclesIso.inv z) = z.val at hz
  rw [hφ, hz] at h
  exact h

end Smoothability
