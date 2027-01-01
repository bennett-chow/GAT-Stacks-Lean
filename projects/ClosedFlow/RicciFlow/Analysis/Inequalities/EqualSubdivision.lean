/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equal subdivisions of a real interval -/

set_option autoImplicit false
noncomputable section
open Set

namespace Real

/-- The ith node of an equal subdivision, extended to every natural index. -/
def equalSubdivision (a b : ℝ) (N i : ℕ) : ℝ := a + (i : ℝ) / N * (b - a)

@[simp]
theorem equalSubdivision_zero (a b : ℝ) (N : ℕ) : equalSubdivision a b N 0 = a := by
  simp only [equalSubdivision, Nat.cast_zero, zero_div, zero_mul, add_zero]

theorem equalSubdivision_last (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    equalSubdivision a b N N = b := by
  unfold equalSubdivision
  rw [div_self (Nat.cast_ne_zero.mpr hN.ne')]
  ring

/-- Every node with index at most N lies in the original ordered interval. -/
theorem equalSubdivision_mem_Icc {a b : ℝ} (hab : a ≤ b) {N i : ℕ}
    (hN : 0 < N) (hi : i ≤ N) : equalSubdivision a b N i ∈ Icc a b := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h₀ : (0 : ℝ) ≤ (i : ℝ) / N := div_nonneg (Nat.cast_nonneg i) hNr.le
  have h₁ : (i : ℝ) / N ≤ 1 := (div_le_one hNr).mpr (Nat.cast_le.mpr hi)
  have hl := mul_nonneg h₀ (sub_nonneg.mpr hab)
  have hu := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hab)
  dsimp only [equalSubdivision, mem_Icc]
  constructor <;> linarith only [hl, hu]

/-- The extended sequence is monotone, including the totalized N=0 case. -/
theorem equalSubdivision_monotone {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    Monotone (equalSubdivision a b N) := by
  intro i j hij
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N))
      (sub_nonneg.mpr hab))

/-- Consecutive subdivision nodes have the exact common increment. -/
theorem equalSubdivision_succ_sub (a b : ℝ) (N i : ℕ) :
    equalSubdivision a b N (i + 1) - equalSubdivision a b N i = (b - a) / N := by
  simp only [equalSubdivision, Nat.cast_add, Nat.cast_one]
  ring

end Real
