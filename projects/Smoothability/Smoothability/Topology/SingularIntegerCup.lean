/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerChange

/-! # Integer coefficient change preserves the actual Alexander--Whitney cup cochain -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology MonoidalCategory
open scoped Simplicial

namespace Smoothability

variable (k : Type) [CommRing k] (X : Type) [TopologicalSpace X]

/-- Ordinary multiplication of actual singular cochains by the Alexander--Whitney diagonal. -/
@[expose] def singularModuleCochainCup (p q n : ℕ) (h : p + q = n)
    (φ : singularModuleCochain k X p) (ψ : singularModuleCochain k X q) :
    singularModuleCochain k X n :=
  TauCeti.ChainComplex.cupCochain k
    ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv)
    (λ_ (ModuleCat.of k k)).hom p q n h φ ψ

/-- The actual cup cochain multiplies the values of the original front and back faces. -/
theorem singularModuleCochainCup_values (p q n : ℕ) (h : p + q = n)
    (φ : singularModuleCochain k X p) (ψ : singularModuleCochain k X q)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    TauCeti.cochainValuesEquiv k (ModuleCat.of k k) (TopCat.toSSet.obj (TopCat.of X)) n
      (singularModuleCochainCup k X p q n h φ ψ) σ =
    TauCeti.cochainValuesEquiv k (ModuleCat.of k k) (TopCat.toSSet.obj (TopCat.of X)) p φ
      ((TopCat.toSSet.obj (TopCat.of X)).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
    TauCeti.cochainValuesEquiv k (ModuleCat.of k k) (TopCat.toSSet.obj (TopCat.of X)) q ψ
      ((TopCat.toSSet.obj (TopCat.of X)).map
        (SimplexCategory.subinterval p q (by omega)).op σ) := by
  have hcup := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom 1)
    (TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal
      (R := ModuleCat.of k k) (S := ModuleCat.of k k) (T := ModuleCat.of k k)
      (M := ModuleCat.of k k) (N := ModuleCat.of k k) (P := ModuleCat.of k k)
      (k := k) (TopCat.of X) (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom
      p q n h φ ψ σ)
  simp only [TauCeti.cochainValuesEquiv_apply, singularModuleCochainCup]
  exact hcup

/-- Coefficient change is multiplicative on the actual cochains, before passing to classes. -/
theorem singularCochainIntegerCast_cup (p q n : ℕ) (h : p + q = n)
    (φ : singularModuleCochain ℤ X p) (ψ : singularModuleCochain ℤ X q) :
    singularCochainIntegerCast k X n (singularModuleCochainCup ℤ X p q n h φ ψ) =
      singularModuleCochainCup k X p q n h
        (singularCochainIntegerCast k X p φ) (singularCochainIntegerCast k X q ψ) := by
  apply (TauCeti.cochainValuesEquiv k (ModuleCat.of k k)
    (TopCat.toSSet.obj (TopCat.of X)) n).injective
  funext σ
  rw [singularCochainIntegerCast_values, singularModuleCochainCup_values,
    singularModuleCochainCup_values, singularCochainIntegerCast_values,
    singularCochainIntegerCast_values, map_mul]

/-- The cup cocycle in the original ordinary singular cochain complex. -/
@[expose] def singularModuleCocycleCup (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles p)
    (ψ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles q) :
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles n :=
  TauCeti.ChainComplex.cupCycles k
    ((TopCat.of X).alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv)
    (λ_ (ModuleCat.of k k)).hom p q n h φ ψ

/-- The cup cocycle retains the original Alexander--Whitney cochain. -/
theorem singularModuleCocycleCup_iCycles (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles p)
    (ψ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles q) :
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).iCycles n (singularModuleCocycleCup k X p q n h φ ψ) =
        singularModuleCochainCup k X p q n h
          (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
            (ModuleCat.of k k)).iCycles p φ)
          (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
            (ModuleCat.of k k)).iCycles q ψ) :=
  TauCeti.ChainComplex.iCycles_cupCycles (k := k) _ _ p q n h φ ψ

/-- The class of the original cup cocycle is the actual singular cup product. -/
theorem singularModuleCup_homologyπ (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles p)
    (ψ : ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).cycles q) :
    singularModuleCup k p q n h
      (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
        (ModuleCat.of k k)).homologyπ p φ)
      (((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
        (ModuleCat.of k k)).homologyπ q ψ) =
    ((TopCat.of X).singularCochainComplex (ModuleCat.of k k) k
      (ModuleCat.of k k)).homologyπ n (singularModuleCocycleCup k X p q n h φ ψ) :=
  TopCat.singularCup_homologyπ (R := ModuleCat.of k k) (S := ModuleCat.of k k)
    (T := ModuleCat.of k k) (M := ModuleCat.of k k) (N := ModuleCat.of k k)
    (P := ModuleCat.of k k) (TopCat.of X) k
    (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom p q n h φ ψ

end Smoothability
