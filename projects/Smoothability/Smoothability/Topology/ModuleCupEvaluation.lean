/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCupPairing

/-! # Actual cup evaluation on actual singular representatives -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory

namespace Smoothability

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- Actual Kronecker evaluation on the displayed cocycle and cycle representatives. -/
theorem singularModuleEvaluation_homologyπ (n : ℕ)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles n)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).cycles n) :
    singularModuleEvaluation k n
      (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
        (ModuleCat.of k k)).homologyπ n φ)
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).homologyπ n c) =
      ModuleCat.Hom.hom (show
        ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).X n ⟶
          ModuleCat.of k k from
        ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)).iCycles n φ)
        (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).iCycles n c) :=
  ConcreteCategory.congr_hom
    (TopCat.singularKronecker_homologyπ (R := ModuleCat.of k k)
      (M := ModuleCat.of k k) (TopCat.of X) k n φ) c

/-- The actual cup pairing evaluates the Alexander--Whitney cup cochain on the original cycle. -/
theorem singularModuleCup_evaluation_homologyπ (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles p)
    (ψ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles q)
    (c : ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).cycles n) :
    singularModuleEvaluation k n
      (singularModuleCup k p q n h
        (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)).homologyπ p φ)
        (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)).homologyπ q ψ))
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).homologyπ n c) =
      (TauCeti.ChainComplex.cupCochain k
        ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv)
        (λ_ (ModuleCat.of k k)).hom p q n h
        (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)).iCycles p φ)
        (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
          (ModuleCat.of k k)).iCycles q ψ))
        (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of k k)).iCycles n c) := by
  rw [singularModuleCup, TopCat.singularCup_homologyπ,
    singularModuleEvaluation_homologyπ, TauCeti.ChainComplex.iCycles_cupCycles]

end Smoothability
