/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # The three actual total-boundary components in degree two -/

public section
noncomputable section
open CategoryTheory Limits Preadditive

universe u

namespace Smoothability
variable {R : Type u} [CommRing R]
  (B : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  (M : ModuleCat.{u} R)
  (b : (B.total (ComplexShape.down ℕ)).X 1 ⟶ M)

/-- On bidegree `(2,0)`, the total boundary is the original horizontal boundary. -/
theorem totalBoundary_two_zero :
    B.ιTotal (ComplexShape.down ℕ) 2 0 2 rfl ≫
      (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b =
        (B.d 2 1).f 0 ≫ (B.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫ b) := by
  rw [HomologicalComplex₂.total_d, add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.ι_D₂_assoc,
    HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), zero_comp, add_zero,
    HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl) 0 1 rfl]
  change ((1 : ℤˣ) • (_ ≫ _)) ≫ _ = _
  rw [one_smul, Category.assoc]

/-- On bidegree `(0,2)`, the total boundary is the original vertical boundary. -/
theorem totalBoundary_zero_two :
    B.ιTotal (ComplexShape.down ℕ) 0 2 2 rfl ≫
      (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b =
        (B.X 0).d 2 1 ≫ (B.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫ b) := by
  rw [HomologicalComplex₂.total_d, add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.ι_D₂_assoc,
    HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_comp, zero_add,
    HomologicalComplex₂.d₂_eq _ _ 0 (show (ComplexShape.down ℕ).Rel 2 1 from rfl) 1 rfl]
  change ((1 : ℤˣ) • (_ ≫ _)) ≫ _ = _
  rw [one_smul, Category.assoc]

/-- The mixed bidegree has the genuine total-complex sign: horizontal minus vertical. -/
theorem totalBoundary_one_one :
    B.ιTotal (ComplexShape.down ℕ) 1 1 2 rfl ≫
      (B.total (ComplexShape.down ℕ)).d 2 1 ≫ b =
        (B.d 1 0).f 1 ≫ (B.ιTotal (ComplexShape.down ℕ) 0 1 1 rfl ≫ b) -
          (B.X 1).d 1 0 ≫ (B.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫ b) := by
  rw [HomologicalComplex₂.total_d, add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc,
    HomologicalComplex₂.ι_D₂_assoc,
    HomologicalComplex₂.d₁_eq _ _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 1 rfl,
    HomologicalComplex₂.d₂_eq _ _ 1 (show (ComplexShape.down ℕ).Rel 1 0 from rfl) 1 rfl]
  change ((1 : ℤˣ) • (_ ≫ _)) ≫ _ + ((-1 : ℤˣ) • (_ ≫ _)) ≫ _ = _
  simp only [Units.neg_smul, one_smul, neg_comp, Category.assoc, sub_eq_add_neg]

end Smoothability
