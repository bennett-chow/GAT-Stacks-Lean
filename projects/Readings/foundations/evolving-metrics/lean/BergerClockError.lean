/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # The cancellation in the Berger extinction clock -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology

namespace RicciFlow.Analysis.BergerClockError

def kernel (x y : ℝ) : ℝ := 1 / (1 - x * y ^ 2) ^ 2
def parameterSlope (x y : ℝ) : ℝ := 2 * y ^ 2 / (1 - x * y ^ 2) ^ 3
def weight (x y : ℝ) : ℝ := y ^ 2 * (1 - y ^ 2) / (1 - x * y ^ 2) ^ 3
def flux (x y : ℝ) : ℝ := y * (1 - y ^ 2) / (1 - x * y ^ 2) ^ 2
def fluxSlope (x y : ℝ) : ℝ := (1 - 3 * y ^ 2 + 3 * x * y ^ 2 - x * y ^ 4) / (1 - x * y ^ 2) ^ 3
def factor (x : ℝ) : ℝ := (1 - x) ^ (2 / 3 : ℝ) * ∫ y in (0 : ℝ)..1, kernel x y

private theorem denominator {x y : ℝ} (hx : x ≤ 3 / 4) (hy : y ∈ Icc (0 : ℝ) 1) :
    (1 : ℝ) / 4 ≤ 1 - x * y ^ 2 := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  have hm := mul_le_mul_of_nonneg_right hx (sq_nonneg y)
  linarith

private theorem good_den {x y : ℝ} (hx : x ≤ 3 / 4) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < 1 - x * y ^ 2 := by linarith [denominator hx hy]

private theorem point_parameter {x y : ℝ} (hd : 0 < 1 - x * y ^ 2) :
    HasDerivAt (fun v => kernel v y) (parameterSlope x y) x := by
  unfold kernel parameterSlope
  have h := (hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).mul_const (y ^ 2))).pow 2)
    (pow_ne_zero _ hd.ne')
  convert h using 1
  · rfl
  · simp [Pi.pow_apply, Pi.sub_apply]
    field_simp [hd.ne']

-- BEGIN READER differentiate_kernel_integral
theorem differentiate_kernel_integral {x : ℝ} (hx : x < 3 / 4) :
    HasDerivAt (fun v => ∫ y in (0 : ℝ)..1, kernel v y)
      (∫ y in (0 : ℝ)..1, parameterSlope x y) x := by
  have hcont : ContinuousOn (kernel x) (Icc 0 1) := by
    unfold kernel
    apply continuousOn_const.div (by fun_prop)
    exact fun y hy => pow_ne_zero _ (good_den hx.le hy).ne'
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (F' := parameterSlope) (bound := fun _ => (128 : ℝ))
    (Iio_mem_nhds hx) ?_ (hcont.intervalIntegrable_of_Icc zero_le_one) ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards with z
    apply Measurable.aestronglyMeasurable
    unfold kernel
    fun_prop
  · apply Measurable.aestronglyMeasurable
    unfold parameterSlope
    fun_prop
  · filter_upwards with y
    intro hy z hz
    rw [uIoc_of_le zero_le_one] at hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have hd := denominator (le_of_lt hz) hy'
    have hp := good_den (le_of_lt hz) hy'
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hd 3
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy'.1 (sub_nonneg.mpr hy'.2)]
    unfold parameterSlope
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos hp 3)]
    nlinarith
  · filter_upwards with y
    intro hy z hz
    rw [uIoc_of_le zero_le_one] at hy
    exact point_parameter (good_den (le_of_lt hz) ⟨hy.1.le, hy.2⟩)
-- END READER differentiate_kernel_integral

-- BEGIN READER flux_derivative
theorem flux_derivative {x y : ℝ} (hd : 1 - x * y ^ 2 ≠ 0) :
    HasDerivAt (flux x) (fluxSlope x y) y := by
  unfold flux fluxSlope
  have hs := hasDerivAt_pow 2 y
  have hn := (hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub hs)
  have hb := (hasDerivAt_const y (1 : ℝ)).sub (hs.const_mul x)
  convert hn.div (hb.pow 2) (pow_ne_zero _ hd) using 1
  · rfl
  · simp [Pi.pow_apply, Pi.sub_apply]
    field_simp [hd]
    ring
-- END READER flux_derivative

-- BEGIN READER flux_integral_zero
theorem flux_integral_zero {x : ℝ} (hx : x ≤ 1 / 2) :
    (∫ y in (0 : ℝ)..1, fluxSlope x y) = 0 := by
  have hp (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) := good_den (show x ≤ 3 / 4 by linarith) hy
  have hc : ContinuousOn (fluxSlope x) (Icc 0 1) := by
    unfold fluxSlope
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun y hy => pow_ne_zero _ (hp y hy).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := flux x)
    (fun y hy => flux_derivative (hp y (by simpa only [uIcc_of_le zero_le_one] using hy)).ne')
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  simp [flux]
-- END READER flux_integral_zero

private theorem integrable_rational {x : ℝ} (hx : x ≤ 1 / 2) (P : ℝ → ℝ)
    (hP : Continuous P) (n : ℕ) :
    IntervalIntegrable (fun y => P y / (1 - x * y ^ 2) ^ n) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  apply hP.continuousOn.div (by fun_prop)
  exact fun y hy => pow_ne_zero _ (good_den (by linarith : x ≤ 3 / 4) hy).ne'

-- BEGIN READER canceled_rate_integral
theorem canceled_rate_integral {x : ℝ} (hx : x ≤ 1 / 2) :
    -(2 / 3) * (∫ y in (0 : ℝ)..1, kernel x y)
      + (1 - x) * (∫ y in (0 : ℝ)..1, parameterSlope x y) =
    (2 / 3) * x * ∫ y in (0 : ℝ)..1, weight x y := by
  have hk : IntervalIntegrable (kernel x) volume 0 1 :=
    integrable_rational hx (fun _ => 1) continuous_const 2
  have hp : IntervalIntegrable (parameterSlope x) volume 0 1 :=
    integrable_rational hx (fun y => 2 * y ^ 2) (by fun_prop) 3
  have hw : IntervalIntegrable (weight x) volume 0 1 :=
    integrable_rational hx (fun y => y ^ 2 * (1 - y ^ 2)) (by fun_prop) 3
  have hf : IntervalIntegrable (fluxSlope x) volume 0 1 :=
    integrable_rational hx (fun y => 1 - 3 * y ^ 2 + 3 * x * y ^ 2 - x * y ^ 4) (by fun_prop) 3
  calc
    _ = ∫ y in (0 : ℝ)..1, -(2 / 3) * kernel x y + (1 - x) * parameterSlope x y := by
      rw [intervalIntegral.integral_add (hk.const_mul _) (hp.const_mul _)]
      simp only [intervalIntegral.integral_const_mul]
    _ = ∫ y in (0 : ℝ)..1, (2 / 3) * (x * weight x y - fluxSlope x y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hd := (good_den (by linarith : x ≤ 3 / 4)
        (by simpa only [uIcc_of_le zero_le_one] using hy)).ne'
      unfold kernel parameterSlope weight fluxSlope
      field_simp [hd]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hw.const_mul _) hf,
        intervalIntegral.integral_const_mul, flux_integral_zero hx]
      ring
-- END READER canceled_rate_integral

-- BEGIN READER factor_derivative
theorem factor_derivative {x : ℝ} (hx : x ≤ 1 / 2) :
    HasDerivAt factor
      ((1 - x) ^ (-(1 / 3) : ℝ) * ((2 / 3) * x) * ∫ y in (0 : ℝ)..1, weight x y) x := by
  have hb : 0 < 1 - x := by linarith
  have hscale := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const
    (p := (2 / 3 : ℝ)) (Or.inl hb.ne')
  have hdiff := hscale.mul (differentiate_kernel_integral (show x < 3 / 4 by linarith))
  have hpower : (1 - x) ^ (2 / 3 : ℝ) = (1 - x) ^ (-(1 / 3) : ℝ) * (1 - x) := by
    calc
      _ = (1 - x) ^ ((-(1 / 3) : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hb, Real.rpow_one]
  convert hdiff using 1
  · rfl
  · simp only [Pi.sub_apply, id_eq, zero_sub, neg_one_mul]
    rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num, hpower]
    linear_combination -(1 - x) ^ (-(1 / 3) : ℝ) * canceled_rate_integral hx
-- END READER factor_derivative

-- BEGIN READER factor_at_zero
theorem factor_at_zero : factor 0 = 1 := by
  simp [factor, kernel]
-- END READER factor_at_zero

private theorem unit_moment :
    (∫ y in (0 : ℝ)..1, y ^ 2 * (1 - y ^ 2)) = 2 / 15 := by
  calc
    _ = ∫ y in (0 : ℝ)..1, y ^ 2 - y ^ 4 := by
      apply intervalIntegral.integral_congr
      intro y _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable ..)
        ((continuous_pow 4).intervalIntegrable ..), integral_pow, integral_pow]
      norm_num

-- BEGIN READER weight_bounds
theorem weight_bounds {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) (hcap : X ≤ 1 / 2) :
    (2 / 15 : ℝ) ≤ ∫ y in (0 : ℝ)..1, weight x y ∧
    (∫ y in (0 : ℝ)..1, weight x y) ≤ (2 / 15) / (1 - X) ^ 3 := by
  have ha : 0 < 1 - X := by linarith
  have hw : IntervalIntegrable (weight x) volume 0 1 :=
    integrable_rational (hX.trans hcap) (fun y => y ^ 2 * (1 - y ^ 2)) (by fun_prop) 3
  have hm : Continuous (fun y : ℝ => y ^ 2 * (1 - y ^ 2)) := by fun_prop
  have hy2 (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : y ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hy.2)]
  constructor
  · rw [← unit_moment]
    apply intervalIntegral.integral_mono_on zero_le_one (hm.intervalIntegrable ..) hw
    intro y hy
    have hden := good_den (by linarith : x ≤ 3 / 4) hy
    have hone : 1 - x * y ^ 2 ≤ 1 := by linarith [mul_nonneg hx (sq_nonneg y)]
    unfold weight
    apply (le_div_iff₀ (pow_pos hden 3)).2
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hy2 y hy)))
      (pow_le_one₀ hden.le hone)
  · calc
      _ ≤ ∫ y in (0 : ℝ)..1, (y ^ 2 * (1 - y ^ 2)) / (1 - X) ^ 3 := by
        apply intervalIntegral.integral_mono_on zero_le_one hw
          ((hm.div_const _).intervalIntegrable ..)
        intro y hy
        unfold weight
        apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hy2 y hy)))
          (pow_pos ha 3)
        exact pow_le_pow_left₀ ha.le (by linarith [mul_le_of_le_one_right hx (hy2 y hy)]) 3
      _ = _ := by rw [intervalIntegral.integral_div, unit_moment]
-- END READER weight_bounds

-- BEGIN READER factor_slope_bounds
theorem factor_slope_bounds {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) (hcap : X ≤ 1 / 2) :
    4 * x / 45 ≤ deriv factor x ∧ deriv factor x ≤ 4 * x / (45 * (1 - X) ^ 4) := by
  have ha : 0 < 1 - X := by linarith
  have hb : 0 < 1 - x := by linarith
  have hone : 1 - x ≤ 1 := by linarith
  have hscale : (1 : ℝ) ≤ (1 - x) ^ (-(1 / 3) : ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hb hone
      (by norm_num : (-(1 / 3) : ℝ) ≤ 0)
  have hupper : (1 - x) ^ (-(1 / 3) : ℝ) ≤ 1 / (1 - X) := by
    calc
      _ ≤ (1 - x) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hone (by norm_num)
      _ ≤ _ := by rw [Real.rpow_neg_one, ← one_div]; gcongr
  obtain ⟨hlo, hup⟩ := weight_bounds hx hX hcap
  have hnon : 0 ≤ ∫ y in (0 : ℝ)..1, weight x y := le_trans (by norm_num) hlo
  rw [(factor_derivative (hX.trans hcap)).deriv]
  constructor
  · calc
      _ = 1 * ((2 / 3) * x) * (2 / 15) := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1 / (1 - X)) * ((2 / 3) * x) * ((2 / 15) / (1 - X) ^ 3) := by gcongr
      _ = _ := by field_simp [ha.ne']; ring
-- END READER factor_slope_bounds

private theorem endpoint_le {X : ℝ} (hX : 0 ≤ X) {g g' : ℝ → ℝ}
    (hd : ∀ z ∈ Icc 0 X, HasDerivAt g (g' z) z)
    (hp : ∀ z ∈ Icc 0 X, 0 ≤ g' z) : g 0 ≤ g X := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 X)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z (interior_subset hz)).deriv.symm ▸ hp z (interior_subset hz))
    (left_mem_Icc.mpr hX) (right_mem_Icc.mpr hX) hX

-- BEGIN READER factor_error
theorem factor_error {x : ℝ} (hx : 0 ≤ x) (hcap : x ≤ 1 / 2) :
    2 * x ^ 2 / 45 ≤ factor x - 1 ∧
    factor x - 1 ≤ 2 * x ^ 2 / (45 * (1 - x) ^ 4) := by
  have hder z (hz : z ∈ Icc 0 x) : HasDerivAt factor (deriv factor z) z :=
    (factor_derivative (hz.2.trans hcap)).differentiableAt.hasDerivAt
  have hquad (b z : ℝ) :
      HasDerivAt (fun u : ℝ => 2 * u ^ 2 / b) (4 * z / b) z := by
    convert (((hasDerivAt_pow 2 z).const_mul 2).div_const b) using 1
    ring
  constructor
  · have h := endpoint_le hx
        (g := fun u => factor u - 2 * u ^ 2 / 45)
        (fun z hz => (hder z hz).sub (hquad 45 z))
        (fun z hz => sub_nonneg.mpr (factor_slope_bounds hz.1 hz.2 hcap).1)
    simp only [factor_at_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, sub_zero] at h
    linarith
  · let b := 45 * (1 - x) ^ 4
    have h := endpoint_le hx
        (g := fun u => 2 * u ^ 2 / b - factor u)
        (fun z hz => (hquad b z).sub (hder z hz))
        (fun z hz => sub_nonneg.mpr (factor_slope_bounds hz.1 hz.2 hcap).2)
    simp only [factor_at_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, zero_sub] at h
    dsimp [b] at h
    linarith
-- END READER factor_error

end RicciFlow.Analysis.BergerClockError
