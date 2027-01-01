/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscScale

/-! # The time powers in the disc penalty -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Choices made before the clock and the moving disc. -/
def nativeDiscChoices (m : ℕ) (K A b C M d : ℝ) : Prop :=
  1 ≤ m ∧ 0 < K ∧ 2 ≤ A ∧ d ≤ A ∧ 0 ≤ C ∧ 0 ≤ M ∧
    8 * A * m * C * M ≤ K ∧ 4 * (1 + A * M) * C * b < K

/-- The clock exponent equals the real dimension of the frame.
The comparison gives the half bound and contradicts the radial ceiling. -/
def nativeDiscPowerContract : Prop :=
  ∀ (m : ℕ) (K A b C M d : ℝ), nativeDiscChoices m K A b C M d →
    ∀ (t u r g a : ℝ), 0 < t → t ≤ b → 1 ≤ u → 0 < r →
    t ^ (m - 1) * g ≤ C * Real.exp (d * u) * r →
    a ^ 2 ≤ g * (2 * A * u ^ 2 * (m / t)) →
    let Z := Real.exp (Real.log K - m * Real.log t + A * (u + Real.log u)) * r
    Z ≤ M → a ≤ 1 / 2 ∧ 4 * (1 + A * M) * g < Z

private theorem power_floor (m : ℕ) (K A d t u r : ℝ) (hk : 0 < K) (ha : 2 ≤ A)
    (hd : d ≤ A) (ht : 0 < t) (hu : 1 ≤ u) (hr : 0 < r) :
    K * Real.exp (d * u) * r * u ^ 2 ≤
      t ^ m * (Real.exp (Real.log K - m * Real.log t + A * (u + Real.log u)) * r) := by
  have hp : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have he : Real.exp (d * u) * u ^ 2 ≤ Real.exp (A * (u + Real.log u)) := by
    have h : d * u + Real.log (u ^ 2) ≤ A * (u + Real.log u) := by
      rw [Real.log_pow, mul_add]
      norm_num
      exact add_le_add (mul_le_mul_of_nonneg_right hd hp.le)
        (mul_le_mul_of_nonneg_right ha (Real.log_nonneg hu))
    simpa only [Real.exp_add, Real.exp_log (pow_pos hp 2)] using Real.exp_le_exp.mpr h
  rw [← Real.log_pow, Real.exp_add, Real.exp_sub, Real.exp_log hk, Real.exp_log (pow_pos ht m)]
  calc
    _ = K * r * (Real.exp (d * u) * u ^ 2) := by ring
    _ ≤ K * r * Real.exp (A * (u + Real.log u)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by field_simp

private theorem cancel_clock (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    t ^ m = t * t ^ (m - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]

private theorem half_row (m : ℕ) (K A C M t u g a r Y Z : ℝ)
    (hm : 1 ≤ m) (hk : 0 < K) (ha : 2 ≤ A) (hc : 0 ≤ C) (ht : 0 < t)
    (hb : 8 * A * m * C * M ≤ K) (hg : t ^ (m - 1) * g ≤ C * Y * r)
    (hr : a ^ 2 ≤ g * (2 * A * u ^ 2 * (m / t)))
    (hf : K * Y * r * u ^ 2 ≤ t ^ m * Z) (hz : Z ≤ M) : a ≤ 1 / 2 := by
  have hp : 0 < A := by linarith
  have H : t ^ m * K * a ^ 2 ≤ t ^ m * K / 4 := by
    calc
      _ ≤ t ^ m * K * (g * (2 * A * u ^ 2 * (m / t))) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (2 * A * m * K * u ^ 2) * (t ^ (m - 1) * g) := by
        rw [cancel_clock m hm]; field_simp
      _ ≤ (2 * A * m * K * u ^ 2) * (C * Y * r) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = (2 * A * m * C) * (K * Y * r * u ^ 2) := by ring
      _ ≤ (2 * A * m * C) * (t ^ m * M) := mul_le_mul_of_nonneg_left
        (hf.trans (mul_le_mul_of_nonneg_left hz (by positivity))) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hb (pow_pos ht m).le]
  rw [show t ^ m * K / 4 = t ^ m * K * (1 / 4) by ring] at H
  have hs := le_of_mul_le_mul_left H (by positivity)
  nlinarith only [hs, sq_nonneg (a - 1 / 2)]

/-- The same choice works however close t is to the restart.
The strict inequality uses only the fixed upper endpoint b. -/
theorem native_disc_power : nativeDiscPowerContract := by
  intro m K A b C M d h t u r g a ht htb hu hr hg hrow Z hz
  obtain ⟨hm, hk, ha, hd, hc, hM, hK, hK'⟩ := h
  have hf := power_floor m K A d t u r hk ha hd ht hu hr
  refine ⟨half_row m K A C M t u g a r (Real.exp (d * u)) Z hm hk ha hc ht hK hg hrow hf hz,
    ?_⟩
  have hp : 0 < A := by linarith
  have he := Real.exp_pos (d * u)
  apply lt_of_mul_lt_mul_left _ (pow_pos ht m).le
  calc
    _ = 4 * (1 + A * M) * t * (t ^ (m - 1) * g) := by rw [cancel_clock m hm]; ring
    _ ≤ 4 * (1 + A * M) * t * (C * Real.exp (d * u) * r) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 4 * (1 + A * M) * C * t * (Real.exp (d * u) * r) := by ring
    _ < K * (Real.exp (d * u) * r) := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_left htb (by positivity)).trans_lt hK') (by positivity)
    _ ≤ K * Real.exp (d * u) * r * u ^ 2 := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)
    _ ≤ _ := hf

end DifferentialGeometry.PDE.RicciFlow
end
