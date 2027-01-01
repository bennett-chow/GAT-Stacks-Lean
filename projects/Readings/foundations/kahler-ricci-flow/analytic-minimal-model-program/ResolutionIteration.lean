/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Integration.LpLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moser iteration for a linear cost in the power

Use the moment method of the project's Analysis/Moser/MomentGain and
the continuous limit lemma from DifferentialGeometry. Here the energy
estimate costs one power of the exponent. Charge each step against
an explicit decreasing remainder to keep that smaller coefficient.
-/

open Filter MeasureTheory DifferentialGeometry.Analysis.Integration

namespace Real

/-- The logarithmic cost still to be paid, starting at exponent
2 q^k. The recurrence below is finite. -/
noncomputable def powerRemainder (C q : ℝ) (k : ℕ) : ℝ :=
  (log C + k * log q + log q / (q - 1)) / (2 * q ^ k * (1 - q⁻¹))

variable {C q : ℝ}

/-- At every stage the remaining cost is nonnegative. -/
theorem powerRemainder_nonneg (hc : 1 ≤ C) (hq : 1 < q) (k : ℕ) :
    0 ≤ powerRemainder C q k := by
  have q0 : 0 < q := by linarith
  have gap : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have gap' := sub_pos.mpr hq
  have lc := log_nonneg hc
  have lq := log_nonneg hq.le
  unfold powerRemainder
  positivity

/-- Cost of a single factor after taking the 2 q^k-th root. -/
theorem powerRemainder_drop (hc : 1 ≤ C) (hq : 1 < q) (k : ℕ) :
    (C * q ^ k) ^ (1 / (2 * q ^ k)) =
      exp (powerRemainder C q k - powerRemainder C q (k + 1)) := by
  have c0 : 0 < C := by linarith
  have q0 : 0 < q := by linarith
  have gap : 0 < 1 - q⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have gap' := sub_pos.mpr hq
  rw [rpow_def_of_pos (by positivity), log_mul c0.ne' (by positivity), log_pow]
  congr 1
  unfold powerRemainder
  rw [pow_succ]
  push_cast
  field_simp
  ring

/-- Take the root in a Sobolev gain. The exponents match because the
next exponent is q times the present one. -/
theorem power_gain_root (hc : 1 ≤ C) (hq : 1 < q) (k : ℕ)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (gain : B ^ (1 / q) ≤ C * q ^ k * A) :
    B ^ (1 / (2 * q ^ (k + 1))) ≤
      exp (powerRemainder C q k - powerRemainder C q (k + 1)) *
        A ^ (1 / (2 * q ^ k)) := by
  have q0 : 0 < q := by linarith
  have c0 : 0 < C := by linarith
  have z := rpow_le_rpow (rpow_nonneg hb _) gain (show 0 ≤ 1 / (2 * q ^ k) by positivity)
  have e : 1 / q * (1 / (2 * q ^ k)) = 1 / (2 * q ^ (k + 1)) := by
    rw [pow_succ]
    field_simp
  rwa [← rpow_mul hb, e, mul_rpow (by positivity) ha, powerRemainder_drop hc hq k] at z

/-- The remaining factor telescopes. In particular no estimate is
obtained by dividing by a norm which might vanish. -/
theorem power_gain_bound {L : ℕ → ℝ} (hl : ∀ k, 0 ≤ L k)
    (hc : 1 ≤ C) (hq : 1 < q)
    (gain : ∀ k, L (k + 1) ^ (1 / q) ≤ C * q ^ k * L k) (j : ℕ) :
    L j ^ (1 / (2 * q ^ j)) ≤ exp (powerRemainder C q 0) * Real.sqrt (L 0) := by
  have bound (k : ℕ) :
      L k ^ (1 / (2 * q ^ k)) ≤
        exp (powerRemainder C q 0 - powerRemainder C q k) * Real.sqrt (L 0) := by
    induction k with
    | zero => simp [Real.sqrt_eq_rpow]
    | succ k ih =>
      refine (power_gain_root hc hq k (hl k) (hl _) (gain k)).trans ?_
      apply (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans
      rw [← mul_assoc, ← exp_add, show powerRemainder C q k - powerRemainder C q (k + 1) +
        (powerRemainder C q 0 - powerRemainder C q k) =
          powerRemainder C q 0 - powerRemainder C q (k + 1) by ring]
  exact (bound j).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (sub_le_self _ (powerRemainder_nonneg hc hq j))) (sqrt_nonneg _))

end Real

namespace MeasureTheory

/-- Continuous Moser bound with one exponent cost per Sobolev step.
The volume need not be normalized. -/
theorem continuous_le_of_linear_moment_gain {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {z : X → ℝ} (hz : Continuous z) (nonneg : ∀ x, 0 ≤ z x)
    {C q : ℝ} (hc : 1 ≤ C) (hq : 1 < q)
    (hi : ∀ k : ℕ, Integrable (fun x => z x ^ (2 * q ^ k)) μ)
    (gain : ∀ k : ℕ, (∫ x, z x ^ (2 * q ^ (k + 1)) ∂μ) ^ (1 / q) ≤
      C * q ^ k * (∫ x, z x ^ (2 * q ^ k) ∂μ)) :
    ∀ x, z x ≤ Real.exp (Real.powerRemainder C q 0) * Real.sqrt (∫ y, z y ^ 2 ∂μ) := by
  let p := fun k : ℕ => 2 * q ^ k
  let L := fun k : ℕ => ∫ x, z x ^ p k ∂μ
  have q0 : 0 < q := by linarith
  have hp (k : ℕ) : 0 < p k := by unfold p; positivity
  have hl (k : ℕ) : 0 ≤ L k := integral_nonneg fun x => Real.rpow_nonneg (nonneg x) _
  have h0 : L 0 = ∫ y, z y ^ 2 ∂μ := by simp [L, p]
  have top : Tendsto p atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt hq)
  refine le_of_integral_rpow_le (by positivity) hp top hz nonneg hi fun k => ?_
  have root := Real.power_gain_bound hl hc hq gain k
  rw [h0] at root
  have e := Real.rpow_le_rpow (Real.rpow_nonneg (hl k) _) root (hp k).le
  change (L k ^ (1 / p k)) ^ p k ≤ _ at e
  rwa [← Real.rpow_mul (hl k), one_div_mul_cancel (hp k).ne', Real.rpow_one] at e

end MeasureTheory
