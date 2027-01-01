/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCup
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-! # Relative cup evaluation and its comparison with the actual absolute pairing -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

variable (k : Type) [CommRing k] (P : TopPair.{0})

/-- Actual relative singular homology over the displayed coefficient ring. -/
abbrev relativeModuleHomology (n : ℕ) : ModuleCat.{0} k :=
  P.singularHomology (ModuleCat.of k k) n

/-- Kronecker evaluation on the original relative chain quotient. -/
@[expose] def relativeModuleEvaluation (n : ℕ) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      (relativeModuleHomology k P n →ₗ[k] k) :=
  ModuleCat.homLinearEquiv.toLinearMap.comp
    (P.singularKronecker (R := ModuleCat.of k k) (M := ModuleCat.of k k) k n)

/-- Evaluation of a relative class on the quotient of an absolute cycle is absolute evaluation. -/
theorem relativeModuleEvaluation_absolute (n : ℕ)
    (a : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (u : singularModuleHomology k n P.fst) :
    relativeModuleEvaluation k P n a (P.singularHomologyπ (ModuleCat.of k k) n u) =
      singularModuleEvaluation k n
        (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) n a) u := by
  change (P.singularKronecker (R := ModuleCat.of k k) (M := ModuleCat.of k k) k n a)
    (P.singularHomologyπ (ModuleCat.of k k) n u) =
    (P.fst.singularKronecker (R := ModuleCat.of k k) (M := ModuleCat.of k k) k n
      (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) n a)) u
  rw [TopPair.singularKronecker_def, TopCat.singularKronecker_def]
  exact (ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.kronecker_naturality (k := k) (Y := ModuleCat.of k k)
      (P.singularChainComplexπ (ModuleCat.of k k)) n a) u).symm

/-- Relative evaluation is natural in the original maps of pairs. -/
theorem relativeModuleEvaluation_natural {Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (a : Q.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (u : relativeModuleHomology k P n) :
    relativeModuleEvaluation k P n (TopPair.singularCohomologyMap f n a) u =
      relativeModuleEvaluation k Q n a (TopPair.singularHomologyMap f (ModuleCat.of k k) n u) :=
  ConcreteCategory.congr_hom
    (TopPair.singularKronecker_naturality (R := ModuleCat.of k k)
      (M := ModuleCat.of k k) f k n a) u

/-- The relative cup product evaluates to the original absolute cup product on absolute cycles. -/
theorem relativeSingularCup_evaluation_absolute (p q n : ℕ) (h : p + q = n)
    (a : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : singularModuleCohomology k q P.fst) (u : singularModuleHomology k n P.fst) :
    relativeModuleEvaluation k P n (relativeSingularCup k P p q n h a b)
      (P.singularHomologyπ (ModuleCat.of k k) n u) =
    singularModuleEvaluation k n
      (singularModuleCup k p q n h
        (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p a) b) u := by
  rw [relativeModuleEvaluation_absolute, relativeSingularCup_absolute]
  rfl

/-- The relative middle-dimensional pairing uses an actual relative four-cycle class. -/
@[expose] def relativeModuleIntersection
    (u : relativeModuleHomology k P 4) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 →ₗ[k]
      singularModuleCohomology k 2 P.fst →ₗ[k] k :=
  (relativeSingularCup k P 2 2 4 rfl).compr₂
    ((LinearMap.applyₗ u).comp (relativeModuleEvaluation k P 4))

/-- The relative intersection evaluation on an absolute cycle is the actual absolute pairing. -/
theorem relativeModuleIntersection_absolute
    (u : singularModuleHomology k 4 P.fst)
    (a : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2)
    (b : singularModuleCohomology k 2 P.fst) :
    relativeModuleIntersection k P (P.singularHomologyπ (ModuleCat.of k k) 4 u) a b =
      singularModuleIntersection k u
        (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) 2 a) b :=
  relativeSingularCup_evaluation_absolute k P 2 2 4 rfl a b u

end Smoothability
