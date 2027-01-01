/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerHomology
public import Smoothability.Topology.IntegralIntersectionCup

/-! # Coefficient change preserves actual evaluation and the intersection pairing -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

local instance integerEvaluationSourceLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) :=
  ModuleCat.Algebra.instLinear

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- Evaluation of the changed cochain on a changed chain is the original integer evaluation. -/
theorem singularCochainIntegerCast_evaluation (n : ℕ)
    (φ : singularModuleCochain ℤ X n)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).X n) :
    singularCochainIntegerCast k X n φ ((singularChainIntegerCastMap k X).f n c) =
      (Int.castRingHom k) (φ c) := by
  have h : (singularChainIntegerCastMap k X).f n ≫
      (ModuleCat.restrictScalars (Int.castRingHom k)).map
        (singularCochainIntegerCast k X n φ) = φ ≫ integerCoefficientMap k := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change singularCochainIntegerCast k X n φ
      ((singularChainIntegerCastMap k X).f n
        ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1)) =
      (Int.castRingHom k)
        (φ ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ 1))
    rw [singularChainIntegerCastMap_simplex, map_one]
    simpa only [TauCeti.cochainValuesEquiv_apply] using
      singularCochainIntegerCast_values k X n φ σ
  exact ConcreteCategory.congr_hom h c

/-- Integer coefficient change preserves the actual Kronecker evaluation on cohomology. -/
theorem singularIntegerCast_evaluation (n : ℕ)
    (a : singularModuleCohomology ℤ n X) (c : singularModuleHomology ℤ n X) :
    singularModuleEvaluation k n (singularCohomologyIntegerCast k X n a)
      (singularHomologyIntegerCast k X n c) =
    (Int.castRingHom k) (singularModuleEvaluation ℤ n a c) := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((TopCat.of X).singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)) n a
  obtain ⟨d, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)) n c
  rw [singularCohomologyIntegerCast_homologyπ, singularHomologyIntegerCast_homologyπ,
    singularModuleEvaluation_homologyπ, singularModuleEvaluation_homologyπ,
    singularCocycleIntegerCast_iCycles, singularCycleIntegerCast_iCycles]
  exact singularCochainIntegerCast_evaluation k X n _ _

/-- Actual cup evaluation commutes with coefficient change in all degrees. -/
theorem singularIntegerCast_cup_evaluation (p q n : ℕ) (h : p + q = n)
    (a : singularModuleCohomology ℤ p X) (b : singularModuleCohomology ℤ q X)
    (c : singularModuleHomology ℤ n X) :
    singularModuleEvaluation k n
      (singularModuleCup k p q n h (singularCohomologyIntegerCast k X p a)
        (singularCohomologyIntegerCast k X q b)) (singularHomologyIntegerCast k X n c) =
    (Int.castRingHom k) (singularModuleEvaluation ℤ n (singularModuleCup ℤ p q n h a b) c) := by
  rw [← singularCohomologyIntegerCast_cup, singularIntegerCast_evaluation]

/-- The ordinary intersection pairing evaluates to the same integer in the new ring. -/
theorem singularIntegerCast_intersection (u : singularModuleHomology ℤ 4 X)
    (a b : singularModuleCohomology ℤ 2 X) :
    singularModuleIntersection k (singularHomologyIntegerCast k X 4 u)
      (singularCohomologyIntegerCast k X 2 a) (singularCohomologyIntegerCast k X 2 b) =
    (Int.castRingHom k) (singularModuleIntersection ℤ u a b) :=
  singularIntegerCast_cup_evaluation k X 2 2 4 rfl a b u

end Smoothability
