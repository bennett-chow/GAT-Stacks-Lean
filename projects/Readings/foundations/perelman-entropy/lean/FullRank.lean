/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Estimates for the entropy argument in full dimension

Two inequalities for the density and its first derivatives over a finite
fiber, the spectral remainder in the change of variables, and the
one-dimensional estimate which controls the derivative of the entropy.
The geometric slice inequality is an input to the last step.
-/

noncomputable section
open Real Set MeasureTheory

namespace RicciFlow.Bamler.FullRank

/-- Write the density on branch j as xⱼ² and its derivative as xⱼ yⱼ.
The logarithmic and quadratic estimates both allow vanishing weights. -/
-- BEGIN READER finite_branches
theorem finite_branches {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    let q := ∑ j ∈ s, x j ^ 2
    (∑ j ∈ s, (x j ^ 2) * log (x j ^ 2)) ≤ q * log q ∧
    (∑ j ∈ s, x j * y j) ^ 2 / q ≤ ∑ j ∈ s, y j ^ 2 := by
  let q := ∑ j ∈ s, x j ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun j _ => sq_nonneg (x j)
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hx : x j ^ 2 ≤ q :=
      Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) hj
    rcases (sq_nonneg (x j)).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (log_le_log h hx) h.le
  · rcases hq.eq_or_lt with h | h
    · change _ / q ≤ _
      rw [← h, div_zero]
      exact Finset.sum_nonneg fun j _ => sq_nonneg _
    apply (div_le_iff₀ h).mpr
    rw [mul_comm]
    exact Finset.sum_mul_sq_le_sq_mul_sq s x y
-- END READER finite_branches

/-- A quadratic bound for the error from the inverse and the Jacobian. -/
-- BEGIN READER inverse_log_bound
theorem inverse_log_bound {z : ℝ} (hz : 1 / 2 ≤ z) :
    0 ≤ z⁻¹ + log z - 1 ∧ z⁻¹ + log z - 1 ≤ 9 * (√z - 1) ^ 2 := by
  have hp : 0 < z := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  refine ⟨by linarith, ?_⟩
  have hs := sq_sqrt hp.le
  have hh : 1 / 2 ≤ √z := by nlinarith [sqrt_nonneg z]
  calc
    _ ≤ z⁻¹ + (z - 1) - 1 := by linarith [log_le_sub_one_of_pos hp]
    _ = (√z + 1) ^ 2 * (√z - 1) ^ 2 / z := by
      rw [← mul_pow, show (√z + 1) * (√z - 1) = z - 1 by nlinarith]
      field_simp
      ring
    _ ≤ _ := by
      apply (div_le_iff₀ hp).mpr
      have h₂ : (√z + 1) ^ 2 ≤ 9 * z := by nlinarith [sq_nonneg (√z - 1 / 2)]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (√z - 1))]
-- END READER inverse_log_bound

/-- The weight is m/(m+z). It keeps the left side above m/2.
The last term can be integrated exactly for z = M(t), d = M'(t). -/
-- BEGIN READER damped_slice
theorem damped_slice {m k z p q r d : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hz : m ≤ z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h : z ≤ p + q * z + 2 * √(r * d)) :
    m / 2 ≤ p + m * q + k⁻¹ * r + k * ((m / (m + z)) ^ 2 * d) := by
  let w := m / (m + z)
  have hx : 0 < m + z := by linarith
  have hw : 0 ≤ w := div_nonneg hm.le hx.le
  have h₁ : w ≤ 1 := (div_le_iff₀ hx).mpr (by linarith)
  have h₂ : m / 2 ≤ w * z := by
    unfold w
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    nlinarith
  have h₃ : w * z ≤ m := by
    unfold w
    rw [div_mul_eq_mul_div, div_le_iff₀ hx]
    nlinarith
  have hy : w * (2 * √(r * d)) ≤ k⁻¹ * r + k * (w ^ 2 * d) := by
    rw [sqrt_mul hr]
    apply le_of_mul_le_mul_left _ hk
    rw [mul_add k (k⁻¹ * r), ← mul_assoc k k⁻¹, mul_inv_cancel₀ hk.ne']
    have hsq := sq_nonneg (√r - k * w * √d)
    nlinarith only [hsq, sq_sqrt hr, congrArg (fun x => k ^ 2 * w ^ 2 * x) (sq_sqrt hd)]
  exact h₂.trans <| (mul_le_mul_of_nonneg_left h hw).trans (by
    change _ ≤ p + m * q + k⁻¹ * r + k * (w ^ 2 * d)
    linarith only [hy, mul_le_mul_of_nonneg_right h₁ hp, mul_le_mul_of_nonneg_right h₃ hq])
-- END READER damped_slice
/-- No upper bound on M at the right endpoint is needed. -/
-- BEGIN READER derivative_weight
theorem derivative_weight {a b m : ℝ} {M d : ℝ → ℝ}
    (hab : a ≤ b) (hm : 0 < m)
    (hM : ∀ t ∈ Icc a b, 0 ≤ M t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt M (d t) t)
    (hc : ContinuousOn d (Icc a b)) :
    IntervalIntegrable (fun t => (m / (m + M t)) ^ 2 * d t) volume a b ∧
    (∫ t in a..b, (m / (m + M t)) ^ 2 * d t) =
      m ^ 2 / (m + M a) - m ^ 2 / (m + M b) := by
  have hn (t) (ht : t ∈ Icc a b) : 0 < m + M t := add_pos_of_pos_of_nonneg hm (hM t ht)
  have cM : ContinuousOn M (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => (m / (m + M t)) ^ 2 * d t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (((continuousOn_const.div (continuousOn_const.add cM)
        (fun t ht => (hn t ht).ne')).pow 2).mul hc)
  refine ⟨hi, ?_⟩
  have h (t) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => -(m ^ 2 / (m + M x))) ((m / (m + M t)) ^ 2 * d t) t := by
    rw [uIcc_of_le hab] at ht
    convert ((hasDerivAt_const t (m ^ 2)).div
      ((hd t ht).const_add m) (hn t ht).ne').neg using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  ring
-- END READER derivative_weight

/-- An inequality with a derivative on the right gives a linear
interior bound. Only the integral of the coefficient q must be small. -/
-- BEGIN READER interior_bound
theorem interior_bound {a b k : ℝ} {M d p q r : ℝ → ℝ}
    (hk : 0 < k) (hl : b - a = 2 * k)
    (hm : 0 ≤ M a) (hM : ∀ t ∈ Icc a b, M a ≤ M t)
    (hd : ∀ t ∈ Icc a b, HasDerivAt M (d t) t)
    (hc : ContinuousOn d (Icc a b))
    (ip : IntervalIntegrable p volume a b)
    (iq : IntervalIntegrable q volume a b)
    (ir : IntervalIntegrable r volume a b)
    (h0 : ∀ t ∈ Icc a b, 0 ≤ p t ∧ 0 ≤ q t ∧ 0 ≤ r t ∧ 0 ≤ d t)
    (h : ∀ t ∈ Icc a b, M t ≤ p t + q t * M t + 2 * √(r t * d t))
    (hs : (∫ t in a..b, q t) ≤ k / 4) :
    k / 4 * M a ≤ (∫ t in a..b, p t) + k⁻¹ * (∫ t in a..b, r t) := by
  have hab : a ≤ b := by linarith
  rcases hm.eq_or_lt with ha | ha
  · rw [← ha, mul_zero]
    exact add_nonneg (intervalIntegral.integral_nonneg hab fun t ht => (h0 t ht).1)
      (mul_nonneg (inv_nonneg.mpr hk.le)
        (intervalIntegral.integral_nonneg hab fun t ht => (h0 t ht).2.2.1))
  obtain ⟨iw, hw⟩ := derivative_weight hab ha (fun t ht => hm.trans (hM t ht)) hd hc
  have he := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := M a / 2))
    (((ip.add (iq.const_mul (M a))).add (ir.const_mul k⁻¹)).add (iw.const_mul k))
    (fun t ht => by
      obtain ⟨hp, hq, hr, hd'⟩ := h0 t ht
      exact damped_slice ha hk (hM t ht) hp hq hr hd' (h t ht))
  rw [intervalIntegral.integral_const, smul_eq_mul, hl,
    intervalIntegral.integral_add ((ip.add (iq.const_mul (M a))).add (ir.const_mul k⁻¹))
      (iw.const_mul k),
    intervalIntegral.integral_add (ip.add (iq.const_mul (M a))) (ir.const_mul k⁻¹),
    intervalIntegral.integral_add ip (iq.const_mul (M a))] at he
  simp only [intervalIntegral.integral_const_mul, hw] at he
  have hb := hm.trans (hM b ⟨hab, le_rfl⟩)
  have h' : M a ^ 2 / (M a + M a) = M a / 2 := by
    field_simp
    ring
  rw [h'] at he
  have hn : 0 ≤ k * (M a ^ 2 / (M a + M b)) := by positivity
  linarith only [he, hn, mul_le_mul_of_nonneg_left hs hm]
-- END READER interior_bound

end RicciFlow.Bamler.FullRank
