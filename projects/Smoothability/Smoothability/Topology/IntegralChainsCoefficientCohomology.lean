/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerCohomology

/-! # Ring-valued cohomology computed on integral chains

An arbitrary coefficient ring need not be flat over the integers. Nevertheless its ordinary
singular cochains agree with integral singular chains dualized into that ring: both are the
same functions on the original simplices, with the same alternating-face differential.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace Smoothability

local instance integralChainsCoefficientLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- The actual integral singular chain complex dualized into the coefficient ring. -/
abbrev integralChainsCoefficientCochains : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ k)

/-- Degreewise comparison preserves the value on every original singular simplex. -/
@[expose] def integralChainsCoefficientCochainEquiv (n : ℕ) :
    (integralChainsCoefficientCochains k X).X n ≃ₗ[ℤ]
      (singularCochainsOverIntegers k X).X n :=
  ((TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ k)
    (TopCat.toSSet.obj (TopCat.of X)) n).trans
      (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
        (TopCat.toSSet.obj (TopCat.of X)) n).symm).toAddEquiv.toIntLinearEquiv

/-- The comparison literally retains the simplex values. -/
theorem integralChainsCoefficientCochainEquiv_values (n : ℕ)
    (φ : (integralChainsCoefficientCochains k X).X n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    TauCeti.cochainValuesEquiv k (ModuleCat.of k k) (TopCat.toSSet.obj (TopCat.of X)) n
      (integralChainsCoefficientCochainEquiv k X n φ) σ =
    TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ k)
      (TopCat.toSSet.obj (TopCat.of X)) n φ σ := by
  exact congrFun ((TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) n).apply_symm_apply _) σ

/-- The coefficient comparison commutes with the original cochain differentials. -/
theorem integralChainsCoefficientCochainEquiv_d (n : ℕ)
    (φ : (integralChainsCoefficientCochains k X).X n) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).d (n + 1) n ≫
        integralChainsCoefficientCochainEquiv k X n φ =
      integralChainsCoefficientCochainEquiv k X (n + 1)
        (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).d (n + 1) n ≫
          φ) := by
  apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) (n + 1)).injective
  funext σ
  erw [TauCeti.cochainValuesEquiv_d, integralChainsCoefficientCochainEquiv_values,
    TauCeti.cochainValuesEquiv_d]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integralChainsCoefficientCochainEquiv_values]

/-- Canonical isomorphism of the actual cochain complexes, without a flatness assumption. -/
@[expose] def integralChainsCoefficientCochainIso :
    integralChainsCoefficientCochains k X ≅ singularCochainsOverIntegers k X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (integralChainsCoefficientCochainEquiv k X n).toModuleIso) (by
      intro i j hij
      have hij : i + 1 = j := hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      exact integralChainsCoefficientCochainEquiv_d k X i φ)

/-- Cohomology with ring coefficients can be computed using the actual integral chains. -/
@[expose] def integralChainsCoefficientCohomologyEquiv (n : ℕ) :
    (integralChainsCoefficientCochains k X).homology n ≃+
      singularModuleCohomology k n X :=
  (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (.up ℕ) n).mapIso
    (integralChainsCoefficientCochainIso k X)) ≪≫
      homologyRestrictIntegerIso k
        ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)) n).toLinearEquiv.toAddEquiv

end Smoothability
