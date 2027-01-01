/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp dual energy for positive semidefinite real bilinear forms -/

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {B : LinearMap.BilinForm ℝ V} (hB : B.IsPosSemidef)

include hB in
/-- Cauchy--Schwarz remains valid for a possibly degenerate positive form. -/
theorem IsPosSemidef.sq_apply_le (x y : V) : (B x y) ^ 2 ≤ B x x * B y y := by
  have hq : ∀ r : ℝ, 0 ≤ B x x * (r * r) + (2 * B x y) * r + B y y := by
    intro r
    have h := hB.nonneg (r • x + y)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hB.isSymm.eq y x] at h
    nlinarith
  have hd := discrim_le_zero hq
  dsimp [discrim] at hd
  linarith

/-- Normalizing a vector of positive energy produces unit energy and attains
its own dual energy. No completeness or nondegeneracy hypothesis is needed. -/
theorem normalized_self_energy (x : V) (hx : 0 < B x x) :
    B ((Real.sqrt (B x x))⁻¹ • x) ((Real.sqrt (B x x))⁻¹ • x) = 1 ∧
      (B x ((Real.sqrt (B x x))⁻¹ • x)) ^ 2 = B x x := by
  have hs := Real.sq_sqrt hx.le
  have hn := (Real.sqrt_pos.mpr hx).ne'
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  constructor <;> field_simp <;> nlinarith

include hB in
/-- The squared pairing on the energy unit ball has a greatest value, equal
to the energy of the representing vector. This includes the zero-energy case. -/
theorem IsPosSemidef.isGreatest_sq_pairing_unit_energy (x : V) :
    IsGreatest {r : ℝ | ∃ y : V, B y y ≤ 1 ∧ r = (B x y) ^ 2} (B x x) := by
  constructor
  · by_cases hx : B x x = 0
    · exact ⟨0, by simp, by simp [hx]⟩
    · have hp : 0 < B x x := lt_of_le_of_ne (hB.nonneg x) (Ne.symm hx)
      obtain ⟨he, hv⟩ := normalized_self_energy x hp
      exact ⟨(Real.sqrt (B x x))⁻¹ • x, he.le, hv.symm⟩
  · rintro r ⟨y, hy, rfl⟩
    exact (hB.sq_apply_le x y).trans (by nlinarith [hB.nonneg x])

include hB in
/-- The supremum formulation of the sharp dual coefficient. -/
theorem IsPosSemidef.sSup_sq_pairing_unit_energy (x : V) :
    sSup {r : ℝ | ∃ y : V, B y y ≤ 1 ∧ r = (B x y) ^ 2} = B x x :=
  (hB.isGreatest_sq_pairing_unit_energy x).isLUB.csSup_eq
    ⟨B x x, (hB.isGreatest_sq_pairing_unit_energy x).1⟩

end LinearMap.BilinForm
