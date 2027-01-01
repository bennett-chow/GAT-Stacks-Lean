/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Expanding solitons on a Lie algebra with an abelian plane

The last vector acts on the first two by a diagonal symmetric part a,b
and a skew part c. Compute the Ricci tensor, and impose the expanding
equation for a derivation in the case a + b ≠ 0. Either the metric is
Einstein or the skew part is zero. Conversely all diagonal brackets
with a² + b² = 1/2 have an explicit solution, including the Sol case.
-/

noncomputable section

open Matrix

namespace RicciFlow.Geometry.PlaneExpander

abbrev Space := Fin 3 → ℝ

def axis : Fin 3 → Space := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

def bracket (a b c : ℝ) (u v : Space) : Space :=
  ![u 2 * (a * v 0 - c * v 1) - v 2 * (a * u 0 - c * u 1),
    u 2 * (c * v 0 + b * v 1) - v 2 * (c * u 0 + b * u 1), 0]

def connection (a b c : ℝ) (u v : Space) : Space :=
  ![-a * u 0 * v 2 - c * u 2 * v 1, -b * u 1 * v 2 + c * u 2 * v 0,
    a * u 0 * v 0 + b * u 1 * v 1]

-- BEGIN READER koszul
theorem koszul (a b c : ℝ) (u v w : Space) :
    2 * (connection a b c u v ⬝ᵥ w) =
      bracket a b c u v ⬝ᵥ w - bracket a b c v w ⬝ᵥ u + bracket a b c w u ⬝ᵥ v := by
  simp [connection, bracket, dotProduct, Fin.sum_univ_succ]
  ring
-- END READER koszul

def curvature (a b c : ℝ) (u v w : Space) : Space :=
  connection a b c u (connection a b c v w) -
    connection a b c v (connection a b c u w) - connection a b c (bracket a b c u v) w

def ricci (a b c : ℝ) (u v : Space) : ℝ :=
  ∑ i : Fin 3, curvature a b c (axis i) u v i

-- BEGIN READER contraction
theorem contraction (a b c : ℝ) (u v : Space) :
    ricci a b c u v = -a * (a + b) * u 0 * v 0 - b * (a + b) * u 1 * v 1 +
      c * (a - b) * (u 0 * v 1 + u 1 * v 0) - (a ^ 2 + b ^ 2) * u 2 * v 2 := by
  simp [ricci, curvature, connection, bracket, axis, Fin.sum_univ_succ]
  ring
-- END READER contraction

def Derives (a b c : ℝ) (D : Space →ₗ[ℝ] Space) : Prop :=
  ∀ u v, D (bracket a b c u v) = bracket a b c (D u) v + bracket a b c u (D v)

def Solves (a b c : ℝ) (D : Space →ₗ[ℝ] Space) : Prop :=
  ∀ u v, (D u ⬝ᵥ v + u ⬝ᵥ D v) / 2 = ricci a b c u v + (u ⬝ᵥ v) / 2

variable {a b c : ℝ} {D : Space →ₗ[ℝ] Space}

-- BEGIN READER components
theorem components (hd : Derives a b c D) :
    c * (D (axis 0) 1 + D (axis 1) 0) = a * D (axis 2) 2 ∧
    -c * (D (axis 0) 1 + D (axis 1) 0) = b * D (axis 2) 2 := by
  have h₀ : bracket a b c (axis 2) (axis 0) = a • axis 0 + c • axis 1 := by
    ext i
    fin_cases i <;> simp [axis, bracket]
  have h₁ : bracket a b c (axis 2) (axis 1) = -c • axis 0 + b • axis 1 := by
    ext i
    fin_cases i <;> simp [axis, bracket]
  have hx := congrFun (hd (axis 2) (axis 0)) 0
  have hy := congrFun (hd (axis 2) (axis 1)) 1
  rw [h₀, map_add, map_smul, map_smul] at hx
  rw [h₁, map_add, map_smul, map_smul] at hy
  simp only [axis, Fin.isValue, cons_val_zero, cons_val_one, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, bracket, cons_val, cons_val', cons_val_fin_one, mul_one, mul_zero, sub_zero,
    zero_mul, add_zero, one_mul, sub_self, neg_smul, Pi.neg_apply, zero_sub, mul_neg,
    zero_add, neg_mul] at hx hy ⊢
  constructor <;> linarith
-- END READER components

-- BEGIN READER constraints
theorem constraints (ht : a + b ≠ 0) (hd : Derives a b c D) (he : Solves a b c D) :
    a ^ 2 + b ^ 2 = 1 / 2 ∧ (c = 0 ∨ a = b) := by
  obtain ⟨hx, hy⟩ := components hd
  have hv : D (axis 2) 2 = 0 := (mul_eq_zero.mp
    (show (a + b) * D (axis 2) 2 = 0 by linarith)).resolve_left ht
  have h₀ := he (axis 2) (axis 2)
  have h₁ := he (axis 0) (axis 1)
  rw [hv] at hx
  simp only [dotProduct, axis, Fin.isValue, cons_val, cons_val', cons_val_fin_one,
    cons_val_one, Fin.sum_univ_succ, cons_val_zero, mul_zero, cons_val_succ,
    Fin.succ_zero_eq_one, Finset.univ_unique, Fin.default_eq_zero, mul_one,
    Finset.sum_singleton, Fin.succ_one_eq_two, zero_add, zero_mul, one_mul, add_self_div_two,
    contraction, neg_mul, sub_self, add_zero, zero_sub, neg_add_rev, Finset.sum_const,
    Finset.card_singleton, one_smul, one_div, sub_zero, zero_div,
    mul_eq_zero] at h₀ h₁ hv hx
  constructor
  · linarith
  · by_cases hc : c = 0
    · exact Or.inl hc
    right
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hc
    linarith [hx.resolve_left hc]
-- END READER constraints

-- BEGIN READER einstein
theorem einstein (hc : a ^ 2 + a ^ 2 = 1 / 2) (c : ℝ) (u v : Space) :
    ricci a a c u v = -(u ⬝ᵥ v) / 2 := by
  simp only [contraction, neg_mul, Fin.isValue, sub_self, mul_zero, zero_mul, add_zero,
    dotProduct, Fin.sum_univ_succ, Fin.succ_zero_eq_one, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Fin.succ_one_eq_two, neg_add_rev]
  linear_combination -(u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * hc
-- END READER einstein

def dilation (a b : ℝ) : Space →ₗ[ℝ] Space where
  toFun u := ![b * (b - a) * u 0, a * (a - b) * u 1, 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' k u := by
    ext i
    fin_cases i <;> simp <;> ring

-- BEGIN READER converse
theorem converse (hh : a ^ 2 + b ^ 2 = 1 / 2) :
    Derives a b 0 (dilation a b) ∧ Solves a b 0 (dilation a b) := by
  constructor
  · intro u v
    ext i
    fin_cases i <;> simp [dilation, bracket] <;> ring
  · intro u v
    simp only [dotProduct, dilation, Fin.isValue, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.sum_univ_succ, cons_val_zero, cons_val_succ, Fin.succ_zero_eq_one,
      Finset.univ_unique, Fin.default_eq_zero, cons_val_fin_one, zero_mul,
      Finset.sum_const_zero, add_zero, mul_zero, contraction, neg_mul, Finset.sum_singleton,
      Fin.succ_one_eq_two]
    linear_combination (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * hh
-- END READER converse

end RicciFlow.Geometry.PlaneExpander
