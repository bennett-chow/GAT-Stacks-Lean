/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralCoefficientEvaluation
public import Smoothability.Topology.SingularIntegerEvaluation

/-! # Integral-chain evaluation equals evaluation on coefficient-changed actual cycles -/

public section
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace Smoothability

local instance coefficientEvaluationLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- The coefficient comparison evaluates on the actual coefficient-changed original chain.
No flatness assumption on the coefficient ring is needed. -/
theorem integralChainsCoefficientCochainEquiv_evaluation (n : ℕ)
    (φ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶
      ModuleCat.of ℤ k)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n) :
    ModuleCat.Hom.hom
      (show ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X n ⟶
        ModuleCat.of k k from integralChainsCoefficientCochainEquiv k X n φ)
        ((singularChainIntegerCastMap k X).f n c) = φ.hom c := by
  let ψ : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X n ⟶
      ModuleCat.of k k := integralChainsCoefficientCochainEquiv k X n φ
  have h : ModuleCat.ofHom (intLinearMapOfAdd
      (ψ.hom.toAddMonoidHom.comp ((singularChainIntegerCastMap k X).f n).hom.toAddMonoidHom)) =
        φ := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (show ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X n ⟶
      ModuleCat.of k k from integralChainsCoefficientCochainEquiv k X n φ)
      ((singularChainIntegerCastMap k X).f n
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1)) =
      φ ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1)
    rw [singularChainIntegerCastMap_simplex, map_one]
    exact (TauCeti.cochainValuesEquiv_apply k (ModuleCat.of k k)
      (TopCat.toSSet.obj (TopCat.of X)) n ψ σ).symm.trans
        ((integralChainsCoefficientCochainEquiv_values k X n φ σ).trans
          (TauCeti.cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ k)
            (TopCat.toSSet.obj (TopCat.of X)) n φ σ))
  exact ConcreteCategory.congr_hom h c

private def coefficientCocycle (n : ℕ)
    (φ : (integralChainsCoefficientCochains k X).cycles n) :
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles n :=
  (cyclesRestrictIntegerIso k
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom
      (HomologicalComplex.cyclesMap (integralChainsCoefficientCochainIso k X).hom n φ)

private theorem coefficientCocycle_homologyπ (n : ℕ)
    (φ : (integralChainsCoefficientCochains k X).cycles n) :
    integralChainsCoefficientCohomologyEquiv k X n
      ((integralChainsCoefficientCochains k X).homologyπ n φ) =
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).homologyπ n
      (coefficientCocycle k X n φ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (integralChainsCoefficientCochainIso k X).hom n) φ
  simp only [ModuleCat.comp_apply] at h
  change (homologyRestrictIntegerIso k
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) n).hom
      (HomologicalComplex.homologyMap (integralChainsCoefficientCochainIso k X).hom n _) = _
  rw [h]
  exact homologyRestrictIntegerIso_homologyπ k _ n _

private theorem coefficientCocycle_iCycles (n : ℕ)
    (φ : (integralChainsCoefficientCochains k X).cycles n) :
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles n
      (coefficientCocycle k X n φ) = integralChainsCoefficientCochainEquiv k X n
        ((integralChainsCoefficientCochains k X).iCycles n φ) := by
  exact (cyclesRestrictIntegerIso_iCycles k _ n
    (HomologicalComplex.cyclesMap (integralChainsCoefficientCochainIso k X).hom n φ)).trans
      (ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (integralChainsCoefficientCochainIso k X).hom n) φ)

/-- Evaluation on integral chains and ordinary evaluation on their coefficient images agree for
all actual cohomology classes, all degrees and every commutative coefficient ring. -/
theorem integralCoefficientEvaluation_eq_singularModuleEvaluation (n : ℕ)
    (a : singularModuleCohomology k n X) (c : singularModuleHomology ℤ n X) :
    integralCoefficientEvaluation k X n a c =
      singularModuleEvaluation k n a (singularHomologyIntegerCast k X n c) := by
  obtain ⟨a, rfl⟩ := (integralChainsCoefficientCohomologyEquiv k X n).surjective a
  obtain ⟨φ, rfl⟩ := (integralChainsCoefficientCochains k X).moduleCat_homologyπ_surjective n a
  obtain ⟨d, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)) n c
  rw [integralCoefficientEvaluation_comparison, coefficientCocycle_homologyπ,
    singularHomologyIntegerCast_homologyπ, singularModuleEvaluation_homologyπ,
    coefficientCocycle_iCycles, singularCycleIntegerCast_iCycles]
  exact (ConcreteCategory.congr_hom
    (TopCat.singularKronecker_homologyπ (R := ModuleCat.of ℤ ℤ)
      (M := ModuleCat.of ℤ k) (TopCat.of X) ℤ n φ) d).trans
        (integralChainsCoefficientCochainEquiv_evaluation k X n _ _).symm

end Smoothability
