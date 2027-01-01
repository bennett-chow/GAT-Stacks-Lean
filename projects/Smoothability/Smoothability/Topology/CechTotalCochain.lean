/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechNerveSingularZero
public import Smoothability.Topology.CechSingularCohomology

/-! # Continuous Čech cochains in the actual Čech–singular total cochains -/

public section
noncomputable section
open CategoryTheory Limits Preadditive TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

/-- A continuous Čech cochain as a functional on the original total-chain complex: its
singular degree-zero component is vertex evaluation, and all positive singular degrees vanish. -/
@[expose] def cechTotalCochain (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    ((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).total
      (ComplexShape.down ℕ)).X n ⟶ ModuleCat.of R A :=
  (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).totalDesc
    (fun p q hpq => by
      by_cases hq : q = 0
      · subst q
        have hp : p = n := hpq
        subst n
        exact cechNerveSingularZeroCochain U p c
      · exact 0)

/-- On the singular-degree-zero summand, the total functional is original vertex evaluation. -/
@[reassoc]
theorem ι_cechTotalCochain_zero (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).ιTotal
      (ComplexShape.down ℕ) n 0 n (Nat.add_zero n) ≫ cechTotalCochain (R := R) U n c =
        cechNerveSingularZeroCochain U n c := by
  rw [cechTotalCochain, HomologicalComplex₂.ι_totalDesc]
  simp

/-- All positive singular degrees are zero in this actual total cochain. -/
@[reassoc]
theorem ι_cechTotalCochain_succ (n p q : ℕ) (h : p + (q + 1) = n)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).ιTotal
      (ComplexShape.down ℕ) p (q + 1) n h ≫ cechTotalCochain (R := R) U n c = 0 := by
  rw [cechTotalCochain, HomologicalComplex₂.ι_totalDesc]
  exact dite_eq_right (Nat.succ_ne_zero q)

/-- The total functional preserves addition of original Čech cochains. -/
theorem cechTotalCochain_add (n : ℕ)
    (c d : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    cechTotalCochain (R := R) U n (c + d) = cechTotalCochain U n c + cechTotalCochain U n d := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  cases q with
  | zero =>
      have hp : p = n := hpq
      subst p
      rw [comp_add, ι_cechTotalCochain_zero, ι_cechTotalCochain_zero,
        ι_cechTotalCochain_zero, map_add]
  | succ q =>
      rw [comp_add, ι_cechTotalCochain_succ, ι_cechTotalCochain_succ,
        ι_cechTotalCochain_succ, zero_add]

/-- The total functional preserves scalar multiplication of original Čech cochains. -/
theorem cechTotalCochain_smul (n : ℕ) (r : R)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    cechTotalCochain (R := R) U n (r • c) = r • cechTotalCochain U n c := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  cases q with
  | zero =>
      have hp : p = n := hpq
      subst p
      rw [Linear.comp_smul, ι_cechTotalCochain_zero, ι_cechTotalCochain_zero, map_smul]
  | succ q =>
      rw [Linear.comp_smul, ι_cechTotalCochain_succ, ι_cechTotalCochain_succ, smul_zero]

/-- The degreewise linear comparison into actual total-complex cochains. -/
@[expose] def cechTotalCochainLinear (n : ℕ) :
    CechContinuousCochain (fun i => (U i : Set X)) A n →ₗ[R]
      (((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).total
      (ComplexShape.down ℕ)).X n ⟶ ModuleCat.of R A) where
  toFun := cechTotalCochain U n
  map_add' := cechTotalCochain_add U n
  map_smul' := cechTotalCochain_smul U n

end Smoothability
