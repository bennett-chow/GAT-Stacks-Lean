import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar heat summability from inverse polynomial weights -/

noncomputable section
namespace Real

/-- A polynomial heat weight is dominated by an explicit multiple of the
half-time heat weight. The estimate also includes the zeroth moment. -/
theorem pow_mul_exp_neg_mul_le_halfTime {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (m : ℕ) :
    x ^ m * Real.exp (-t * x) ≤
      ((m.factorial : ℝ) / (t / 2) ^ m) * Real.exp (-(t / 2) * x) := by
  have hd : 0 < t / 2 := by positivity
  have hp := Real.pow_div_factorial_le_exp ((t / 2) * x) (mul_nonneg hd.le hx) m
  have hf : (0 : ℝ) < m.factorial := by positivity
  have h := (div_le_iff₀ hf).mp hp
  rw [mul_pow] at h
  have hscale : x ^ m ≤ ((m.factorial : ℝ) / (t / 2) ^ m) * Real.exp ((t / 2) * x) := by
    have hb : x ^ m * (t / 2) ^ m ≤ Real.exp ((t / 2) * x) * (m.factorial : ℝ) := by
      simpa only [mul_comm] using h
    calc
      _ ≤ (Real.exp ((t / 2) * x) * (m.factorial : ℝ)) / (t / 2) ^ m :=
        (le_div_iff₀ (pow_pos hd m)).mpr hb
      _ = _ := by ring
  have he : Real.exp ((t / 2) * x) * Real.exp (-t * x) =
      Real.exp (-(t / 2) * x) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (((m.factorial : ℝ) / (t / 2) ^ m) * Real.exp ((t / 2) * x)) *
        Real.exp (-t * x) := mul_le_mul_of_nonneg_right hscale (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, he]

/-- A shifted polynomial heat multiplier has an explicit bound. -/
theorem one_add_pow_mul_heat_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (p : ℕ) :
    (r + 1) ^ p * Real.exp (-t * r) ≤
      Real.exp t * ((p.factorial : ℝ) / (t / 2) ^ p) := by
  have hh := pow_mul_exp_neg_mul_le_halfTime (show 0 ≤ r + 1 by positivity) ht p
  have hex : Real.exp (-(t / 2) * (r + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hc : 0 ≤ (p.factorial : ℝ) / (t / 2) ^ p := by positivity
  have heq : (r + 1) ^ p * Real.exp (-t * r) =
      Real.exp t * ((r + 1) ^ p * Real.exp (-t * (r + 1))) := by
    rw [mul_left_comm, ← Real.exp_add]
    rw [show t + -t * (r + 1) = -t * r by ring]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hh.trans ((mul_le_mul_of_nonneg_left hex hc).trans_eq
    (mul_one _))) (Real.exp_pos _).le

end Real

namespace Real
variable {ι : Type*}

/-- Square summability of any inverse polynomial weight controls every positive
time exponential heat sum for nonnegative rates. -/
theorem summable_heat_of_inverse_power_square
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (p : ℕ)
    (hs : Summable (fun j => (((rate j + 1) ^ p)⁻¹) ^ 2))
    {t : ℝ} (ht : 0 < t) : Summable (fun j => exp (-t * rate j)) := by
  let C := exp t * ((Nat.factorial (p * 2) : ℝ) / (t / 2) ^ (p * 2))
  apply Summable.of_nonneg_of_le (fun j => (exp_pos _).le) _ (hs.mul_left C)
  intro j
  have hn : (rate j + 1) ^ p ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith [hrate j]))
  have hh := mul_le_mul_of_nonneg_right (one_add_pow_mul_heat_le (hrate j) ht (p * 2))
    (sq_nonneg (((rate j + 1) ^ p)⁻¹))
  have he : ((rate j + 1) ^ (p * 2) * exp (-t * rate j)) *
      (((rate j + 1) ^ p)⁻¹) ^ 2 = exp (-t * rate j) := by
    rw [pow_mul, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
  exact he ▸ hh

end Real
