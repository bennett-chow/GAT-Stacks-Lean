/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralRelativeCohomologyCoefficients
public import Smoothability.Topology.IntegralCupComparison
public import Smoothability.Topology.RelativeCupCochain
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCapToAbsolute

/-! # Relative cup and original integral cap agree on actual representatives -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory DifferentialGeometry.Topology

namespace Smoothability

local instance integralRelativeCupLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable {X : Type} [TopologicalSpace X] (A : Set X)
local notation "P" => TopPair.ofSubset (X := TopCat.of X) A
local notation "R" => ModuleCat.of ℤ ℤ

/-- On representatives, the actual relative chain comparison preserves the quotient. -/
theorem integralRelativeChainsModuleIso_π_apply (n : ℕ)
    (c : (integralSingularChains X).X n) :
    (integralRelativeChainsModuleIso A).hom.f n ((integralRelativeChainSequence A).g.f n c) =
      ((P).singularChainComplexπ R).f n ((integralSingularChainsModuleIso X).hom.f n c) := by
  have h := congrArg (fun f => f.f n) (integralRelativeChainsModuleIso_π A)
  exact ConcreteCategory.congr_hom h c

/-- The relative cochain comparison agrees with the ambient functional on every quotient chain. -/
theorem integralRelativeCochainsModuleIso_inclusion_apply (n : ℕ)
    (φ : (integralRelativeCochains A).X n) :
    ((P).singularChainComplexπ R).f n ≫
        (show ((P).singularChainComplex R).X n ⟶ R from
          (integralRelativeCochainsModuleIso A).hom.f n φ) =
      integralSingularCochainModuleEquiv X n ((integralRelativeCochainInclusion A).f n φ) := by
  have h := congrArg (fun f => f.f n) (integralRelativeCochainsModuleIso_inclusion A)
  exact ConcreteCategory.congr_hom h φ

/-- On arbitrary relative chains, ordinary relative cup evaluation is the original relative cap
followed by the original absolute cochain. No cycle or manifold hypotheses are needed. -/
theorem integralRelativeModuleCupCochain_cap (p q : ℕ)
    (φ : (integralRelativeCochains A).X p) (ψ : integralSingularCochain q X)
    (c : (integralRelativeChains A).X (p + q)) :
    TauCeti.ChainComplex.cupCochain ℤ (relativeAlexanderWhitney ℤ P) (λ_ R).hom
      p q (p + q) rfl
      (show ((P).singularChainComplex R).X p ⟶ R from
        (integralRelativeCochainsModuleIso A).hom.f p φ)
      (integralSingularCochainModuleEquiv X q ψ)
      ((integralRelativeChainsModuleIso A).hom.f (p + q) c) =
        (ψ (integralRelativeCapProductToAbsolute A p q φ c)).down := by
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) (p + q) c
  change _ = (ψ (integralRelativeCapProductToAbsolute A p q φ
    ((integralRelativeChainSequence A).g.f (p + q) b))).down
  rw [integralRelativeCapProductToAbsolute_π]
  erw [integralRelativeChainsModuleIso_π_apply]
  have h := ConcreteCategory.congr_hom
    (relativeCupCochain_quotient ℤ P p q (p + q) rfl
      (show ((P).singularChainComplex R).X p ⟶ R from
        (integralRelativeCochainsModuleIso A).hom.f p φ)
      (integralSingularCochainModuleEquiv X q ψ))
    ((integralSingularChainsModuleIso X).hom.f (p + q) b)
  change TauCeti.ChainComplex.cupCochain ℤ (relativeAlexanderWhitney ℤ P) (λ_ R).hom
    p q (p + q) rfl _ _
    (((P).singularChainComplexπ R).f (p + q)
      ((integralSingularChainsModuleIso X).hom.f (p + q) b)) = _ at h
  erw [h, integralRelativeCochainsModuleIso_inclusion_apply]
  exact integralModuleCupCochain_cap X p q _ ψ b

end Smoothability
