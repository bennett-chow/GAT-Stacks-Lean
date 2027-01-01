/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralCohomologyCoefficients
public import Smoothability.Topology.ModuleCupEvaluation
public import IndexTheory.Donaldson.IntegralEvaluation

/-! # Comparing ordinary cup evaluation with the original integral cap pairing -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory DifferentialGeometry.Topology
open IndexTheory.Donaldson
open scoped Simplicial

namespace Smoothability

local instance integralCupComparisonLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (X : Type) [TopologicalSpace X]

/-- On actual simplices, the ordinary cup cochain evaluates to the product of the original
integral values on the Alexander--Whitney front and back faces. -/
theorem integralModuleCupCochain_simplex (p q : ℕ)
    (φ : integralSingularCochain p X) (ψ : integralSingularCochain q X)
    (σ : integralSingularSimplex (p + q) X) :
    TauCeti.ChainComplex.cupCochain ℤ
      ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv)
      (λ_ (ModuleCat.of ℤ ℤ)).hom p q (p + q) rfl
      (integralSingularCochainModuleEquiv X p φ) (integralSingularCochainModuleEquiv X q ψ)
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1) =
        (φ (integralSimplexChain p ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval 0 p (by omega)).op σ))).down *
        (ψ (integralSimplexChain q ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval p q le_rfl).op σ))).down := by
  have h := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom 1)
    (TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal
      (R := ModuleCat.of ℤ ℤ) (S := ModuleCat.of ℤ ℤ) (T := ModuleCat.of ℤ ℤ)
      (M := ModuleCat.of ℤ ℤ) (N := ModuleCat.of ℤ ℤ) (P := ModuleCat.of ℤ ℤ)
      (k := ℤ) (TopCat.of X)
      (λ_ (ModuleCat.of ℤ ℤ)).inv (λ_ (ModuleCat.of ℤ ℤ)).hom p q (p + q) rfl
      (integralSingularCochainModuleEquiv X p φ) (integralSingularCochainModuleEquiv X q ψ) σ)
  change _ = integralSingularCochainModuleEquiv X p φ
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval 0 p (by omega)).op σ) 1) *
    integralSingularCochainModuleEquiv X q ψ
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.obj (TopCat.of X)).map
          (SimplexCategory.subinterval p q le_rfl).op σ) 1) at h
  rw [integralSingularCochainModuleEquiv_simplex,
    integralSingularCochainModuleEquiv_simplex] at h
  exact h

/-- On every original chain, cup evaluation agrees with the original first cap followed by
evaluation by the second cochain. This is a representative identity, with no manifold hypotheses. -/
theorem integralModuleCupCochain_cap (p q : ℕ)
    (φ : integralSingularCochain p X) (ψ : integralSingularCochain q X)
    (c : (integralSingularChains X).X (p + q)) :
    TauCeti.ChainComplex.cupCochain ℤ
      ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv)
      (λ_ (ModuleCat.of ℤ ℤ)).hom p q (p + q) rfl
      (integralSingularCochainModuleEquiv X p φ) (integralSingularCochainModuleEquiv X q ψ)
      ((integralSingularChainsModuleIso X).hom.f (p + q) c) =
        (ψ (integralSingularCapProduct p q φ c)).down := by
  let F := TauCeti.ChainComplex.cupCochain ℤ
    ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℤ ℤ)).inv)
    (λ_ (ModuleCat.of ℤ ℤ)).hom p q (p + q) rfl
    (integralSingularCochainModuleEquiv X p φ) (integralSingularCochainModuleEquiv X q ψ)
  have h : F.hom.comp ((integralSingularChainsModuleIso X).hom.f (p + q)).hom =
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toLinearMap.comp
        (ψ.comp (integralSingularCapProduct p q φ)) := by
    apply (integralSingularChainBasis (p + q) X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply]
    change F ((integralSingularChainsModuleIso X).hom.f (p + q)
      (integralSimplexChain (p + q) σ)) =
        (ψ (integralSingularCapProduct p q φ (integralSimplexChain (p + q) σ))).down
    rw [integralSingularChainsModuleIso_hom_simplex]
    dsimp only [F]
    rw [integralModuleCupCochain_simplex, integralSingularCapProduct_simplex, map_zsmul]
    rfl
  exact LinearMap.congr_fun h c

end Smoothability
