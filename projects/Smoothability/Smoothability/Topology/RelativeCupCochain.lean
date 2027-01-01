/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCupEvaluation

/-! # Relative cup evaluation on actual cochain and cycle representatives -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory

namespace Smoothability

variable (k : Type) [CommRing k] (P : TopPair.{0})
local notation "Rₖ" => ModuleCat.of k k

/-- Relative cup cochains evaluate on quotient chains by the original absolute cup formula. -/
theorem relativeCupCochain_quotient (p q n : ℕ) (h : p + q = n)
    (φ : (P.singularChainComplex Rₖ).X p ⟶ Rₖ)
    (ψ : ((TopCat.toSSet.obj P.fst).chainComplex Rₖ).X q ⟶ Rₖ) :
    (P.singularChainComplexπ Rₖ).f n ≫
        TauCeti.ChainComplex.cupCochain k (relativeAlexanderWhitney k P)
          (λ_ Rₖ).hom p q n h φ ψ =
      TauCeti.ChainComplex.cupCochain k
        (P.fst.alexanderWhitneyDiagonal (λ_ Rₖ).inv) (λ_ Rₖ).hom p q n h
        ((P.singularChainComplexπ Rₖ).f p ≫ φ) ψ := by
  have he := TauCeti.ChainComplex.cupCochain_naturality (k := k)
    (relativeAlexanderWhitney k P) (λ_ Rₖ).hom
    (P.fst.alexanderWhitneyDiagonal (λ_ Rₖ).inv)
    (P.singularChainComplexπ Rₖ) (P.singularChainComplexπ Rₖ) (𝟙 _)
    (singularChainComplexπ_relativeAlexanderWhitney k P) p q n h φ ψ
  erw [HomologicalComplex.id_f, Category.id_comp] at he
  exact he.symm

/-- Relative Kronecker evaluation retains the actual cocycle and cycle values. -/
theorem relativeModuleEvaluation_homologyπ (n : ℕ)
    (φ : (P.singularCochainComplex Rₖ k Rₖ).cycles n)
    (c : (P.singularChainComplex Rₖ).cycles n) :
    relativeModuleEvaluation k P n
      ((P.singularCochainComplex Rₖ k Rₖ).homologyπ n φ)
      ((P.singularChainComplex Rₖ).homologyπ n c) =
      (show (P.singularChainComplex Rₖ).X n ⟶ Rₖ from
        (P.singularCochainComplex Rₖ k Rₖ).iCycles n φ)
        ((P.singularChainComplex Rₖ).iCycles n c) :=
  ConcreteCategory.congr_hom (P.singularKronecker_homologyπ
    (R := Rₖ) (M := Rₖ) k n φ) c

/-- The relative cup pairing is the original relative cup cochain on its representatives. -/
theorem relativeSingularCup_evaluation_homologyπ (p q n : ℕ) (h : p + q = n)
    (φ : (P.singularCochainComplex Rₖ k Rₖ).cycles p)
    (ψ : (P.fst.singularCochainComplex Rₖ k Rₖ).cycles q)
    (c : (P.singularChainComplex Rₖ).cycles n) :
    relativeModuleEvaluation k P n
      (relativeSingularCup k P p q n h
        ((P.singularCochainComplex Rₖ k Rₖ).homologyπ p φ)
        ((P.fst.singularCochainComplex Rₖ k Rₖ).homologyπ q ψ))
      ((P.singularChainComplex Rₖ).homologyπ n c) =
      (TauCeti.ChainComplex.cupCochain k (relativeAlexanderWhitney k P)
        (λ_ Rₖ).hom p q n h
        ((P.singularCochainComplex Rₖ k Rₖ).iCycles p φ)
        ((P.fst.singularCochainComplex Rₖ k Rₖ).iCycles q ψ))
        ((P.singularChainComplex Rₖ).iCycles n c) := by
  erw [relativeSingularCup, TauCeti.ChainComplex.cup_homologyπ,
    relativeModuleEvaluation_homologyπ, TauCeti.ChainComplex.iCycles_cupCycles]
  rfl

end Smoothability
