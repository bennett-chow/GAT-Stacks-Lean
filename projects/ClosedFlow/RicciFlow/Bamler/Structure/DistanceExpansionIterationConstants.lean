/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionBudgets
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Uniform finite-iteration budgets for distance expansion -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- Transport coefficients updated after each short step. No monotonicity
of the short-step bound in its input budget is assumed. -/
def distanceExpansionIteratedBound (n : ℕ) (Y D β : ℝ) : ℕ → ℝ
  | 0 => max 1 |D|
  | k + 1 => distanceExpansionShortBound n Y (distanceExpansionIteratedBound n Y D β k) β

theorem distanceExpansionIteratedBound_pos (n : ℕ) (Y D : ℝ) {β : ℝ}
    (hβ : 0 < β) (k : ℕ) : 0 < distanceExpansionIteratedBound n Y D β k := by
  cases k with
  | zero => exact zero_lt_one.trans_le (le_max_left _ _)
  | succ k => exact distanceExpansionShortBound_pos n Y _ hβ

/-- A finite minimum of all thresholds needed by the updated budgets. -/
def distanceExpansionIteratedThreshold (n : ℕ) (Y D β : ℝ) : ℕ → ℝ
  | 0 => β / 8
  | k + 1 => min (distanceExpansionIteratedThreshold n Y D β k)
      (distanceExpansionShortThreshold n Y (distanceExpansionIteratedBound n Y D β k) β)

theorem distanceExpansionIteratedThreshold_pos (n : ℕ) (Y D : ℝ) {β : ℝ}
    (hβ : 0 < β) (k : ℕ) : 0 < distanceExpansionIteratedThreshold n Y D β k := by
  induction k with
  | zero => exact div_pos hβ (by norm_num)
  | succ k ih => exact lt_min ih (distanceExpansionShortThreshold_pos_le n Y _ hβ).1

theorem distanceExpansionIteratedThreshold_antitone (n : ℕ) (Y D β : ℝ) :
    Antitone (distanceExpansionIteratedThreshold n Y D β) := by
  apply antitone_nat_of_succ_le
  intro k
  exact min_le_left _ _

theorem distanceExpansionIteratedThreshold_le_step (n : ℕ) (Y D β : ℝ)
    {i k : ℕ} (hik : i < k) :
    distanceExpansionIteratedThreshold n Y D β k ≤
      distanceExpansionShortThreshold n Y (distanceExpansionIteratedBound n Y D β i) β :=
  ((distanceExpansionIteratedThreshold_antitone n Y D β) (Nat.succ_le_of_lt hik)).trans
    (min_le_right _ _)

theorem distanceExpansionIteratedThreshold_le (n : ℕ) (Y D β : ℝ) (k : ℕ) :
    distanceExpansionIteratedThreshold n Y D β k ≤ β / 8 :=
  (distanceExpansionIteratedThreshold_antitone n Y D β) (Nat.zero_le k)

/-- A fixed number of short steps covering the whole common time band. -/
def distanceExpansionStepCount (β : ℝ) : ℕ := ⌈2 * β⁻¹ ^ 2⌉₊ + 1

theorem distanceExpansionStepCount_pos (β : ℝ) : 0 < distanceExpansionStepCount β :=
  Nat.succ_pos _

theorem distanceExpansionStepCount_bound (β : ℝ) :
    2 * β⁻¹ ^ 2 ≤ (distanceExpansionStepCount β : ℝ) := by
  have hh : (2 * β⁻¹ ^ 2 : ℝ) ≤ (⌈2 * β⁻¹ ^ (2 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
  have hi := Nat.cast_le (α := ℝ).mpr (Nat.le_succ ⌈2 * β⁻¹ ^ (2 : ℕ)⌉₊)
  exact hh.trans hi

/-- This many equal subintervals always meets the short-step length bound. -/
theorem distanceExpansion_step_size_le {β r w v : ℝ} (hβ : 0 < β)
    (hgap : v - w ≤ β⁻¹ * r ^ 2) :
    (v - w) / (distanceExpansionStepCount β : ℝ) ≤ β * r ^ 2 / 2 := by
  have hN : (0 : ℝ) < distanceExpansionStepCount β :=
    Nat.cast_pos.mpr (distanceExpansionStepCount_pos β)
  apply (div_le_iff₀ hN).mpr
  have hh := mul_le_mul_of_nonneg_right (distanceExpansionStepCount_bound β)
    (div_nonneg (mul_nonneg hβ.le (sq_nonneg r)) (by norm_num : (0 : ℝ) ≤ 2))
  have heq : 2 * β⁻¹ ^ 2 * (β * r ^ 2 / 2) = β⁻¹ * r ^ 2 := by
    field_simp [hβ.ne']
  rw [heq] at hh
  exact hgap.trans (hh.trans_eq (mul_comm _ _))

/-- Final distance coefficient also covers backward or equal-time comparisons. -/
def distanceExpansionBound (n : ℕ) (Y D β : ℝ) : ℝ :=
  max (max 1 |D|) (distanceExpansionIteratedBound n Y D β (distanceExpansionStepCount β))

theorem distanceExpansionBound_pos (n : ℕ) (Y D β : ℝ) :
    0 < distanceExpansionBound n Y D β :=
  zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

/-- The global error threshold is chosen from only n,Y,D,β. -/
def distanceExpansionThreshold (n : ℕ) (Y D β : ℝ) : ℝ :=
  distanceExpansionIteratedThreshold n Y D β (distanceExpansionStepCount β)

theorem distanceExpansionThreshold_pos_le (n : ℕ) (Y D : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < distanceExpansionThreshold n Y D β ∧ distanceExpansionThreshold n Y D β ≤ β / 8 :=
  ⟨distanceExpansionIteratedThreshold_pos n Y D hβ _,
    distanceExpansionIteratedThreshold_le n Y D β _⟩

end RicciFlow.Bamler.Structure
