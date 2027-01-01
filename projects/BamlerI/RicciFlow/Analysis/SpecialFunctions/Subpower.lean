/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Subpower moment weights and logarithmic tails

The moment weight and its growth estimates use actual real powers and logarithms.
The tail integral is reduced to a positive stretched exponential by logarithmic substitution.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace Real

/-- A nonnegative-variable moment weight growing more slowly than every fixed power above one. -/
def subpowerMomentWeight (κ r : ℝ) : ℝ := r * exp (κ * sqrt (log (1 + r)))

/-- The moment weight vanishes at zero. -/
@[simp] theorem subpowerMomentWeight_zero (κ : ℝ) : subpowerMomentWeight κ 0 = 0 := by
  simp [subpowerMomentWeight]

/-- Nonnegative inputs give nonnegative moment weight. -/
theorem subpowerMomentWeight_nonneg (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ subpowerMomentWeight κ r := mul_nonneg hr (exp_pos _).le

/-- Positive inputs give positive moment weight. -/
theorem subpowerMomentWeight_pos (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < subpowerMomentWeight κ r := mul_pos hr (exp_pos _)

/-- The moment weight is measurable on the real line. -/
theorem measurable_subpowerMomentWeight (κ : ℝ) : Measurable (subpowerMomentWeight κ) := by
  unfold subpowerMomentWeight
  fun_prop

/-- For nonnegative parameter, the moment weight increases on the nonnegative half-line. -/
theorem subpowerMomentWeight_monotoneOn {κ : ℝ} (hκ : 0 ≤ κ) :
    MonotoneOn (subpowerMomentWeight κ) (Ici 0) := by
  intro r hr s hs hrs
  dsimp [subpowerMomentWeight]
  gcongr
  linarith [show 0 ≤ r from hr]

/-- For nonnegative parameter and input, the moment weight controls the first moment. -/
theorem le_subpowerMomentWeight {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    r ≤ subpowerMomentWeight κ r := by
  exact le_mul_of_one_le_right hr (one_le_exp_iff.mpr (mul_nonneg hκ (sqrt_nonneg _)))

private theorem mul_le_sq_div_add (κ x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    κ * x ≤ κ ^ 2 / (4 * δ) + δ * x ^ 2 := by
  have h : κ * x - δ * x ^ 2 ≤ κ ^ 2 / (4 * δ) :=
    (le_div_iff₀ (by positivity : 0 < 4 * δ)).2 (by nlinarith [sq_nonneg (κ - 2 * δ * x)])
  linarith

/-- An explicit Young-inequality bound by any strictly superlinear power. -/
theorem subpowerMomentWeight_le_rpow (κ : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 1 ≤ r) :
    subpowerMomentWeight κ r ≤ exp (κ ^ 2 / (4 * δ)) * 2 ^ δ * r ^ (1 + δ) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlog : 0 ≤ log (1 + r) := log_nonneg (by linarith)
  have hY := mul_le_sq_div_add κ (sqrt (log (1 + r))) hδ
  rw [sq_sqrt hlog] at hY
  calc
    subpowerMomentWeight κ r ≤ r * exp (κ ^ 2 / (4 * δ) + δ * log (1 + r)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hY) hr0.le
    _ = exp (κ ^ 2 / (4 * δ)) * r * (1 + r) ^ δ := by
      rw [exp_add, rpow_def_of_pos (by linarith : 0 < 1 + r)]
      simp only [mul_comm δ (log (1 + r))]
      ring
    _ ≤ exp (κ ^ 2 / (4 * δ)) * r * (2 * r) ^ δ := by gcongr; linarith
    _ = exp (κ ^ 2 / (4 * δ)) * 2 ^ δ * r ^ (1 + δ) := by
      rw [mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hr0.le, rpow_add hr0, rpow_one]
      ring

/-- The moment weight is little-o of every power with exponent strictly greater than one. -/
theorem subpowerMomentWeight_isLittleO_rpow (κ : ℝ) {p : ℝ} (hp : 1 < p) :
    subpowerMomentWeight κ =o[atTop] (fun r : ℝ => r ^ p) := by
  let δ := (p - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgap : 0 < p - (1 + δ) := by dsimp [δ]; linarith
  have hbig : subpowerMomentWeight κ =O[atTop] (fun r : ℝ => r ^ (1 + δ)) := by
    refine isBigO_iff.mpr ⟨exp (κ ^ 2 / (4 * δ)) * 2 ^ δ, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 ≤ r := le_trans zero_le_one hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (subpowerMomentWeight_nonneg κ hr0),
      abs_of_nonneg (rpow_nonneg hr0 _)] using subpowerMomentWeight_le_rpow κ hδ hr
  apply hbig.trans_isLittleO
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hzero
    exact ((rpow_pos_of_pos hr p).ne' hzero).elim
  · refine (tendsto_rpow_neg_atTop hgap).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← rpow_sub hr]
    congr 1
    ring

/-- The logarithmic subpower tail is integrable away from zero when its decay rate is positive. -/
theorem integrableOn_log_subpower_tail {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r⁻¹ * exp (-c * sqrt (log r))) (Ioi 1) := by
  have h : IntegrableOn (fun u : ℝ => exp (-c * sqrt u)) (Ioi 0) := by
    simpa only [rpow_zero, one_mul, ← sqrt_eq_rpow] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := (1 / 2 : ℝ)) (b := c)
        (by norm_num) (by norm_num) hc
  simpa only [smul_eq_mul] using
    (integrableOn_comp_log_Ioi (fun u : ℝ => exp (-c * sqrt u)) zero_lt_one).2
      (by simpa only [log_one] using h)

/-- The boundary factor in the logarithmic subpower tail tends to zero. -/
theorem tendsto_exp_neg_sqrt_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => exp (-c * sqrt (log r))) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  exact (tendsto_sqrt_atTop.comp tendsto_log_atTop).const_mul_atTop_of_neg (neg_neg_of_pos hc)

end Real
