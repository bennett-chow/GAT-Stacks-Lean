/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The signed areas and the time intervals in the heat estimate

The first graph shows the second spatial derivative of the Gaussian on the line
at time one. The second graph uses the time factor in a Hessian estimate in
arbitrary dimension. The spatial moment bound is a separate input in the book.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace RicciFlow.HeatCancellation

-- BEGIN READER kernel
/-- The heat kernel on the line at age one. -/
def kernel (z : ℝ) : ℝ := exp (-(z ^ 2) / 4) / √(4 * π)

/-- The slope of the Gaussian. -/
def slope (z : ℝ) : ℝ := -z / 2 * kernel z

/-- The signed ordinate of the first graph. -/
def ordinate (z : ℝ) : ℝ := (z ^ 2 - 2) / 4 * kernel z
-- END READER kernel

-- BEGIN READER first
theorem hasDerivAt_kernel (z : ℝ) : HasDerivAt kernel (slope z) z := by
  unfold slope kernel
  convert! (((((hasDerivAt_id' z).pow 2).neg.div_const 4).exp).div_const √(4 * π)) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring
-- END READER first

-- BEGIN READER second
theorem hasDerivAt_slope (z : ℝ) : HasDerivAt slope (ordinate z) z := by
  unfold slope
  convert! ((hasDerivAt_id' z).neg.div_const 2).mul (hasDerivAt_kernel z) using 1
  unfold slope ordinate
  simp only [Pi.neg_apply]
  ring
-- END READER second

-- BEGIN READER area
private theorem area (a b : ℝ) :
    (∫ z in a..b, ordinate z) = slope b - slope a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_slope z) ?_
  have h : Continuous ordinate := by
    unfold ordinate kernel
    fun_prop
  exact h.intervalIntegrable _ _
-- END READER area

/-- Signed area in the middle. The zeroes of the graph are at ±√2. -/
-- BEGIN READER middle
theorem middle_area (a : ℝ) :
    (∫ z in (-a)..a, ordinate z) = -a * kernel a := by
  rw [area]
  unfold slope kernel
  rw [neg_sq]
  ring
-- END READER middle

-- BEGIN READER decay
private theorem decay : Tendsto slope atTop (𝓝 0) := by
  have hu : Tendsto (fun z : ℝ => z * exp (-z)) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hd : Tendsto (fun z : ℝ => z * exp (-(z ^ 2) / 4)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      exact mul_nonneg hz (exp_pos _).le
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with z hz
      have h : 0 ≤ z := by linarith
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) h
  have heq : slope = fun z : ℝ => (z * exp (-(z ^ 2) / 4)) * (-1 / 2 / √(4 * π)) := by
    funext z
    unfold slope kernel
    ring
  rw [heq]
  simpa only [zero_mul] using hd.mul_const (-1 / 2 / √(4 * π))
-- END READER decay

/-- The two tails together have the opposite signed area. -/
-- BEGIN READER tails
theorem outer_area (a : ℝ) :
    Tendsto (fun R : ℝ => (∫ z in (-R)..(-a), ordinate z) + (∫ z in a..R, ordinate z))
      atTop (𝓝 (a * kernel a)) := by
  have heq : (fun R : ℝ => (∫ z in (-R)..(-a), ordinate z) + (∫ z in a..R, ordinate z)) =
      fun R => a * kernel a + 2 * slope R := by
    funext R
    rw [area, area]
    unfold slope kernel
    rw [neg_sq, neg_sq]
    ring
  rw [heq]
  simpa only [mul_zero, add_zero] using (decay.const_mul 2).const_add (a * kernel a)
-- END READER tails

/-- The age interval with upper endpoint 4⁻ʲ, before division by the first bar. -/
-- BEGIN READER definition
def block (α : ℝ) (j : ℕ) : ℝ :=
  ∫ r in (1 / 4 : ℝ) ^ (j + 1)..(1 / 4 : ℝ) ^ j, r ^ (-1 + α / 2)
-- END READER definition

-- BEGIN READER endpoint
private theorem endpoint (α : ℝ) (j : ℕ) :
    ((1 / 4 : ℝ) ^ j) ^ (α / 2) = ((2 : ℝ) ^ (-α)) ^ j := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have heq : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
  rw [heq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (-2 : ℝ) * (α / 2) = -α by ring]
-- END READER endpoint

/-- Every step to a quarter of the age multiplies the bound by 2⁻ᵅ. -/
-- BEGIN READER values
theorem block_value {α : ℝ} (hα : 0 < α) (j : ℕ) :
    block α j = (2 / α) * (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ j := by
  unfold block
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -1 + α / 2)),
    show -1 + α / 2 + 1 = α / 2 by ring, endpoint, endpoint, pow_succ]
  ring
-- END READER values

/-- The full sum, including all intervals omitted from the graph. -/
-- BEGIN READER sum
theorem sum_blocks {α : ℝ} (hα : 0 < α) : HasSum (block α) (2 / α) := by
  have hq : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs := (hasSum_geometric_of_lt_one (by positivity) hq).mul_left
    ((2 / α) * (1 - (2 : ℝ) ^ (-α)))
  rw [mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hq.ne'), mul_one] at hs
  rw [show block α = fun j => (2 / α) * (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ j
    from funext (block_value hα)]
  exact hs
-- END READER sum

/-- The estimate before using cancellation gives the same integral on each interval. -/
-- BEGIN READER zero
theorem block_zero (j : ℕ) : block 0 j = log 4 := by
  unfold block
  simp only [zero_div, add_zero, Real.rpow_neg_one]
  rw [integral_inv_of_pos (by positivity) (by positivity), pow_succ]
  have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
  congr 1
  field_simp
-- END READER zero

end RicciFlow.HeatCancellation
