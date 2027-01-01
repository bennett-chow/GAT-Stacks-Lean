/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechTotalCochain

/-! # The cochain comparison commutes with the actual total differential -/

public section
noncomputable section
open CategoryTheory Limits Preadditive TopologicalSpace

universe u

namespace Smoothability
variable {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
  {R A : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul R A]

private theorem horizontal_positive (n p q : ℕ) (hpq : p + (q + 1) = n + 1)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).d₁
      (ComplexShape.down ℕ) p (q + 1) n ≫ cechTotalCochain (R := R) U n c = 0 := by
  cases p with
  | zero =>
      rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_comp]
  | succ p =>
      have h : p + (q + 1) = n := by omega
      rw [HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl)
        (q + 1) n h, Linear.units_smul_comp, Category.assoc,
        ι_cechTotalCochain_succ, comp_zero, smul_zero]

private theorem vertical_positive (n p q : ℕ) (hpq : p + (q + 2) = n + 1)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    (TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).d₂
      (ComplexShape.down ℕ) p (q + 2) n ≫ cechTotalCochain (R := R) U n c = 0 := by
  have h : p + (q + 1) = n := by omega
  rw [HomologicalComplex₂.d₂_eq _ _ p
    (show (ComplexShape.down ℕ).Rel (q + 2) (q + 1) from rfl) n h,
    Linear.units_smul_comp, Category.assoc, ι_cechTotalCochain_succ, comp_zero, smul_zero]

/-- The full total-chain boundary pulls the continuous Čech cochain back to its actual Čech
coboundary. The vertical contribution is zero because coefficients are discrete. -/
theorem cechTotalCochain_differential [DiscreteTopology A] (n : ℕ)
    (c : CechContinuousCochain (fun i => (U i : Set X)) A n) :
    ((TauCeti.TopCat.openCoverSingularBicomplex U (ModuleCat.of R R)).total
      (ComplexShape.down ℕ)).d (n + 1) n ≫ cechTotalCochain (R := R) U n c =
        cechTotalCochain U (n + 1)
          (cechContinuousDifferential (R := R) (fun i => (U i : Set X)) n c) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  rw [HomologicalComplex₂.total_d, add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.ι_D₂_assoc]
  cases q with
  | zero =>
      have hp : p = n + 1 := hpq
      subst p
      rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), zero_comp, add_zero,
        ι_cechTotalCochain_zero]
      rw [HomologicalComplex₂.d₁_eq _ _
        (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl) 0 n (Nat.add_zero n)]
      change ((1 : ℤˣ) • (_ ≫ _)) ≫ _ = _
      rw [one_smul, Category.assoc, ι_cechTotalCochain_zero,
        cechNerveSingularZeroCochain_horizontal]
  | succ q =>
      rw [horizontal_positive U n p q hpq, zero_add, ι_cechTotalCochain_succ]
      cases q with
      | zero =>
          have hp : p = n := by change p + 1 = n + 1 at hpq; omega
          subst p
          rw [HomologicalComplex₂.d₂_eq _ _ n
            (show (ComplexShape.down ℕ).Rel 1 0 from rfl) n (Nat.add_zero n),
            Linear.units_smul_comp, Category.assoc, ι_cechTotalCochain_zero,
            cechNerveSingularZeroCochain_vertical, smul_zero]
      | succ q => exact vertical_positive U n p q hpq c

/-- Continuous Čech cochains with discrete coefficients map into the original Čech–singular
cochain complex by the original vertex evaluations. -/
@[expose] def continuousCechToSingularTotal [DiscreteTopology A] :
    cechContinuousComplex (R := R) (A := A) (fun i => (U i : Set X)) ⟶
      CechSingularCochainComplex U (ModuleCat.of R R) (ModuleCat.of R A) :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (cechTotalCochainLinear (R := R) U n))
    (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact cechTotalCochain_differential U n c)

end Smoothability
