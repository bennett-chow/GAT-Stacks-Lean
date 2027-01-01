/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted estimate for the radius of the complex Taylor series.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A positive radius from bounds for the iterated derivatives

Use a step of size r/(2n) at order n. The factorial in the Taylor
coefficient leaves a factor of n^n/n!, which is bounded by exp(n).
-/

noncomputable section
open Filter
open scoped NNReal ENNReal

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The formal series of normalized complex derivatives at x. -/
def complexTaylor (f : E → ℂ) (x : E) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f x

/-- The derivative bound gives a positive radius of convergence.
Identifying the sum with the original function is a separate step. -/
theorem expansion_radius (f : E → ℂ) (x : E) (r C : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (hb : ∀ (n : ℕ) (a : ℝ), 0 < a → (n : ℝ) * a < r →
      ‖iteratedFDeriv ℂ n f x‖ ≤ C * (2 / a) ^ n) :
    0 < (complexTaylor f x).radius := by
  let ρ : ℝ≥0 := ⟨r / (4 * Real.exp 1), by positivity⟩
  have hρ : 0 < (ρ : ℝ≥0∞) := by
    apply ENNReal.coe_pos.mpr
    apply NNReal.coe_pos.mp
    change 0 < r / (4 * Real.exp 1)
    positivity
  refine hρ.trans_le ((complexTaylor f x).le_radius_of_eventually_le C ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let a := r / (2 * (n : ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hna : (n : ℝ) * a < r := by
    unfold a
    rw [← div_div, mul_div_cancel₀ _ hn'.ne']
    exact half_lt_self hr
  have hscale : 2 / a * (ρ : ℝ) = (n : ℝ) / Real.exp 1 := by
    change 2 / (r / (2 * (n : ℝ))) * (r / (4 * Real.exp 1)) = _
    rw [div_div_eq_mul_div, div_mul_div_cancel₀ hr.ne', ← mul_assoc,
      show (2 : ℝ) * 2 = 4 by norm_num, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have he : (n : ℝ) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
  rw [complexTaylor, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (C * (2 / a) ^ n) * (ρ : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb n a ha hna)
        (by positivity)) (pow_nonneg ρ.coe_nonneg n)
    _ = C * (((n : ℝ) ^ n / n.factorial) / Real.exp 1 ^ n) := by
      rw [mul_assoc (n.factorial : ℝ)⁻¹, mul_assoc C, ← mul_pow, hscale, div_pow]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ C := mul_le_of_le_one_right hC ((div_le_one (pow_pos (Real.exp_pos 1) n)).mpr he)

end MMPCheck.Projective
end
