import IndexTheory.Donaldson.ThetaSupport
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A verified first step toward theta nonvanishing

This proves nonvanishing in an explicit high strip, and transports nonvanishing
through the already established S and T² transformations. It does not yet prove
nonvanishing on the whole upper half-plane.
-/
namespace IndexTheory.Donaldson
open Complex
open scoped UpperHalfPlane

/-- The elementary geometric-series bound is strictly below one as soon as
exp(-π Im τ) < 1/3. -/
theorem jacobiTheta_ne_zero_of_exp_lt_third {τ : ℂ} (hτ : 0 < τ.im)
    (hq : Real.exp (-Real.pi * τ.im) < 1 / 3) : jacobiTheta τ ≠ 0 := by
  have hden : 0 < 1 - Real.exp (-Real.pi * τ.im) := by linarith
  have hb : 2 / (1 - Real.exp (-Real.pi * τ.im)) *
      Real.exp (-Real.pi * τ.im) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hden]
    linarith
  have hn := (norm_jacobiTheta_sub_one_le hτ).trans_lt hb
  intro hz
  simp [hz] at hn

/-- An explicit open strip on which the denominator in the Elkies quotient is
known to be nonzero. No claim about the other cusp is hidden in this lemma. -/
theorem jacobiTheta_ne_zero_of_log_three_lt {τ : ℂ}
    (hτ : Real.log 3 < Real.pi * τ.im) : jacobiTheta τ ≠ 0 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have him : 0 < τ.im := by nlinarith [Real.pi_pos]
  apply jacobiTheta_ne_zero_of_exp_lt_third him
  rw [neg_mul, Real.exp_neg]
  have hthree : (3 : ℝ) < Real.exp (Real.pi * τ.im) := by
    calc
      3 = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ < _ := Real.exp_lt_exp.mpr hτ
  simpa only [one_div] using
    (inv_lt_inv₀ (Real.exp_pos (Real.pi * τ.im)) (by norm_num : (0 : ℝ) < 3)).mpr hthree

/-- This strip contains the standard SL₂ fundamental domain. Extending the
result to all of ℍ still needs the half-shifted series and coset transport. -/
theorem jacobiTheta_ne_zero_of_half_le_im {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) :
    jacobiTheta τ ≠ 0 := by
  apply jacobiTheta_ne_zero_of_log_three_lt
  have hlog : Real.log 3 < (3 : ℝ) / 2 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)).mpr
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
    norm_num at h
    linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith [Real.pi_pos]

/-- The modular inversion factor is nonzero in the upper half-plane. -/
theorem theta_S_factor_ne_zero (τ : ℍ) : (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
  apply Complex.cpow_ne_zero_iff.mpr
  left
  apply mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
  intro hz
  have hi := congrArg Complex.im hz
  have hp := τ.im_pos
  simp at hi
  exact (ne_of_gt hp) hi

theorem jacobiTheta_S_ne_zero_iff (τ : ℍ) :
    jacobiTheta (ModularGroup.S • τ : ℍ) ≠ 0 ↔ jacobiTheta τ ≠ 0 := by
  rw [jacobiTheta_S_smul, mul_ne_zero_iff]
  exact and_iff_right (theta_S_factor_ne_zero τ)

theorem jacobiTheta_T_sq_ne_zero_iff (τ : ℍ) :
    jacobiTheta (ModularGroup.T ^ 2 • τ : ℍ) ≠ 0 ↔ jacobiTheta τ ≠ 0 := by
  rw [jacobiTheta_T_sq_smul]

end IndexTheory.Donaldson
