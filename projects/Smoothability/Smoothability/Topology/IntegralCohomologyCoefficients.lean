/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import Smoothability.Topology.IntegralHomologyCoefficients
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

/-! # The original integral cochains and ordinary module-valued singular cochains

The comparison changes the coefficient object from `ULift ℤ` to `ℤ`, and changes
bundled linear maps to categorical module morphisms. Both changes are explicit
isomorphisms on the actual singular chain complexes.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
open scoped ContinuousMap

namespace Smoothability

local instance integralCoefficientComparisonLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (X : Type) [TopologicalSpace X]

/-- The actual singular-chain isomorphism induced by removing the coefficient universe lift. -/
@[expose] def integralSingularChainsModuleIso :
    integralSingularChains X ≅ (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ) :=
  ((singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of X)

/-- The coefficient change carries each original simplex generator to the same simplex. -/
theorem integralSingularChainsModuleIso_hom_simplex (n : ℕ)
    (σ : integralSingularSimplex n X) :
    (integralSingularChainsModuleIso X).hom.f n (integralSimplexChain n σ) =
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1 := by
  exact ConcreteCategory.congr_hom
    (TauCeti.SSet.ιChainComplex_chainComplexFunctor_map_app_f
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom σ) (ULift.up 1)

/-- The inverse coefficient change also preserves the same simplex generator. -/
theorem integralSingularChainsModuleIso_inv_simplex (n : ℕ)
    (σ : integralSingularSimplex n X) :
    (integralSingularChainsModuleIso X).inv.f n
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1) =
        integralSimplexChain n σ := by
  exact ConcreteCategory.congr_hom
    (TauCeti.SSet.ιChainComplex_chainComplexFunctor_map_app_f
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.inv σ) 1

/-- Actual cochain coordinates, removing the lift from both source coefficients and values. -/
@[expose] def integralSingularCochainModuleEquiv (n : ℕ) :
    integralSingularCochain n X ≃ₗ[ℤ]
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶
        ModuleCat.of ℤ ℤ) :=
  (LinearEquiv.arrowCongr
    ((HomologicalComplex.eval _ _ n).mapIso (integralSingularChainsModuleIso X)).toLinearEquiv
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)).trans
      (ModuleCat.homLinearEquiv (R := ℤ) (S := ℤ)
        (M := ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n)
        (N := ModuleCat.of ℤ ℤ)).symm

/-- Evaluation of the comparison is the original functional on the inverse coefficient change. -/
theorem integralSingularCochainModuleEquiv_apply (n : ℕ) (φ : integralSingularCochain n X)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n) :
    integralSingularCochainModuleEquiv X n φ c =
      (φ ((integralSingularChainsModuleIso X).inv.f n c)).down := rfl

/-- The original integer value on each singular simplex is unchanged. -/
theorem integralSingularCochainModuleEquiv_simplex (n : ℕ) (φ : integralSingularCochain n X)
    (σ : integralSingularSimplex n X) :
    integralSingularCochainModuleEquiv X n φ
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1) =
        (φ (integralSimplexChain n σ)).down := by
  rw [integralSingularCochainModuleEquiv_apply, integralSingularChainsModuleIso_inv_simplex]

/-- The comparison commutes with the actual alternating-face coboundaries. -/
@[expose] def integralSingularCochainsModuleIso :
    integralSingularCochains X ≅
      (TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (integralSingularCochainModuleEquiv X n).toModuleIso) ?_
  intro i j _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change integralSingularCochain i X at φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change (φ ((integralSingularChainsModuleIso X).inv.f i
    (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).d j i c))).down =
      (φ ((integralSingularChains X).d j i
        ((integralSingularChainsModuleIso X).inv.f j c))).down
  exact congrArg (fun c => (φ c).down)
    (ConcreteCategory.congr_hom ((integralSingularChainsModuleIso X).inv.comm j i) c).symm

/-- The original integral singular cohomology is naturally the usual module cohomology. -/
@[expose] def integralSingularCohomologyModuleEquiv (n : ℕ) :
    integralSingularCohomology n X ≃ₗ[ℤ] singularModuleCohomology ℤ n X :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso
    (integralSingularCochainsModuleIso X)).toLinearEquiv

/-- Pullback commutes with the cochain comparison along the original continuous map. -/
theorem integralSingularCochainsModuleIso_naturality
    {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) :
    integralSingularCochainMap f ≫ (integralSingularCochainsModuleIso X).hom =
      (integralSingularCochainsModuleIso Y).hom ≫
        TopCat.singularCochainComplexMap (R := ModuleCat.of ℤ ℤ)
          (k := ℤ) (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom f) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change integralSingularCochain n Y at φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change (φ ((integralSingularChainMap f).f n
    ((integralSingularChainsModuleIso X).inv.f n c))).down =
      (φ ((integralSingularChainsModuleIso Y).inv.f n
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
          (ModuleCat.of ℤ ℤ)).f n c))).down
  have h := congrArg (fun F => F.f n)
    (((singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).inv.naturality (TopCat.ofHom f))
  exact congrArg (fun c => (φ c).down) (ConcreteCategory.congr_hom h c).symm

/-- The induced cohomology equivalence preserves the actual pullback maps. -/
theorem integralSingularCohomologyModuleEquiv_naturality (n : ℕ)
    {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (a : integralSingularCohomology n Y) :
    integralSingularCohomologyModuleEquiv X n (integralSingularCohomologyMap n f a) =
      singularModuleCohomologyMap ℤ n f (integralSingularCohomologyModuleEquiv Y n a) := by
  have h := congrArg (fun F => HomologicalComplex.homologyMap F n)
    (integralSingularCochainsModuleIso_naturality X f)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h a

end Smoothability
