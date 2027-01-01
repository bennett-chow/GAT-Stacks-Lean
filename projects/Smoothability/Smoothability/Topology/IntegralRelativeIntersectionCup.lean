/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralRelativeCupComparison
public import Smoothability.Topology.IntegralCohomologyEvaluation
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCapToAbsoluteHomology

/-! # Relative cup evaluation equals the original integral cap evaluation -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

local instance integralRelativeIntersectionLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable {X : Type} [TopologicalSpace X] (A : Set X)
local notation "P" => TopPair.ofSubset (X := TopCat.of X) A
local notation "R" => ModuleCat.of ℤ ℤ

/-- The original relative cohomology comparison preserves the displayed cocycle class. -/
theorem integralRelativeCohomologyModuleEquiv_homologyπ (n : ℕ)
    (φ : (integralRelativeCochains A).cycles n) :
    integralRelativeCohomologyModuleEquiv n A ((integralRelativeCochains A).homologyπ n φ) =
      ((P).singularCochainComplex R ℤ R).homologyπ n
        (HomologicalComplex.cyclesMap (integralRelativeCochainsModuleIso A).hom n φ) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (integralRelativeCochainsModuleIso A).hom n) φ

/-- The original relative homology comparison preserves the displayed cycle class. -/
theorem integralRelativeHomologyModuleEquiv_homologyπ (n : ℕ)
    (c : (integralRelativeChains A).cycles n) :
    integralRelativeHomologyModuleEquiv n A ((integralRelativeChains A).homologyπ n c) =
      ((P).singularChainComplex R).homologyπ n
        (HomologicalComplex.cyclesMap (integralRelativeChainsModuleIso A).hom n c) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (integralRelativeChainsModuleIso A).hom n) c

/-- The relative cocycle representative is the original comparison on cochains. -/
theorem integralRelativeCochainsModuleIso_cycles (n : ℕ)
    (φ : (integralRelativeCochains A).cycles n) :
    ((P).singularCochainComplex R ℤ R).iCycles n
      (HomologicalComplex.cyclesMap (integralRelativeCochainsModuleIso A).hom n φ) =
        (integralRelativeCochainsModuleIso A).hom.f n ((integralRelativeCochains A).iCycles n φ) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (integralRelativeCochainsModuleIso A).hom n) φ

/-- The relative cycle representative is the original comparison on chains. -/
theorem integralRelativeChainsModuleIso_cycles (n : ℕ)
    (c : (integralRelativeChains A).cycles n) :
    ((P).singularChainComplex R).iCycles n
      (HomologicalComplex.cyclesMap (integralRelativeChainsModuleIso A).hom n c) =
        (integralRelativeChainsModuleIso A).hom.f n ((integralRelativeChains A).iCycles n c) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (integralRelativeChainsModuleIso A).hom n) c

/-- The relative cup/cap comparison on actual cocycle and relative-cycle representatives. -/
theorem integralRelativeCohomologyComparison_cup_cycles (p q : ℕ)
    (φ : (integralRelativeCochains A).cycles p)
    (ψ : (integralSingularCochains X).cycles q)
    (c : (integralRelativeChains A).cycles (p + q)) :
    relativeModuleEvaluation ℤ P (p + q)
      (relativeSingularCup ℤ P p q (p + q) rfl
        (integralRelativeCohomologyModuleEquiv p A ((integralRelativeCochains A).homologyπ p φ))
        (integralSingularCohomologyModuleEquiv X q ((integralSingularCochains X).homologyπ q ψ)))
      (integralRelativeHomologyModuleEquiv (p + q) A
        ((integralRelativeChains A).homologyπ (p + q) c)) =
      ((show integralSingularCochain q X from (integralSingularCochains X).iCycles q ψ)
        (integralRelativeCapProductToAbsolute A p q
          ((integralRelativeCochains A).iCycles p φ)
          ((integralRelativeChains A).iCycles (p + q) c))).down := by
  erw [integralRelativeCohomologyModuleEquiv_homologyπ,
    integralSingularCohomologyModuleEquiv_homologyπ,
    integralRelativeHomologyModuleEquiv_homologyπ,
    relativeSingularCup_evaluation_homologyπ,
    integralRelativeCochainsModuleIso_cycles, integralSingularCochainsModuleIso_cycles,
    integralRelativeChainsModuleIso_cycles]
  exact integralRelativeModuleCupCochain_cap A p q _ _ _

/-- Ordinary relative cup evaluation is exactly the original cap-to-absolute evaluation.
This identity holds for every space, pair, degree, and integral relative homology class. -/
theorem integralRelativeCohomologyComparison_cup_cap (p q : ℕ)
    (a : integralRelativeCohomology p A) (b : integralSingularCohomology q X)
    (c : integralRelativeHomology (p + q) A) :
    relativeModuleEvaluation ℤ P (p + q)
      (relativeSingularCup ℤ P p q (p + q) rfl
        (integralRelativeCohomologyModuleEquiv p A a)
        (integralSingularCohomologyModuleEquiv X q b))
      (integralRelativeHomologyModuleEquiv (p + q) A c) =
        capEvaluation q b (integralRelativeCohomologyCapToAbsolute A p q a c) := by
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeCochains A).sc p) a
  obtain ⟨ψ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc q) b
  obtain ⟨z, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc (p + q)) c
  rw [integralRelativeCohomologyCapToAbsolute_class, capEvaluation_class]
  erw [integralRelativeCapToAbsoluteCycleMap_apply]
  have h := integralRelativeCohomologyComparison_cup_cycles A p q
    (((integralRelativeCochains A).sc p).moduleCatCyclesIso.inv φ)
    (((integralSingularCochains X).sc q).moduleCatCyclesIso.inv ψ)
    (((integralRelativeChains A).sc (p + q)).moduleCatCyclesIso.inv z)
  have hφ := ConcreteCategory.congr_hom
    ((integralRelativeCochains A).sc p).moduleCatCyclesIso_inv_iCycles φ
  have hψ := ConcreteCategory.congr_hom
    ((integralSingularCochains X).sc q).moduleCatCyclesIso_inv_iCycles ψ
  have hz := ConcreteCategory.congr_hom
    ((integralRelativeChains A).sc (p + q)).moduleCatCyclesIso_inv_iCycles z
  change (integralRelativeCochains A).iCycles p
    (((integralRelativeCochains A).sc p).moduleCatCyclesIso.inv φ) = φ.val at hφ
  change (integralSingularCochains X).iCycles q
    (((integralSingularCochains X).sc q).moduleCatCyclesIso.inv ψ) = ψ.val at hψ
  change (integralRelativeChains A).iCycles (p + q)
    (((integralRelativeChains A).sc (p + q)).moduleCatCyclesIso.inv z) = z.val at hz
  rw [hφ, hψ, hz] at h
  exact h

end Smoothability
