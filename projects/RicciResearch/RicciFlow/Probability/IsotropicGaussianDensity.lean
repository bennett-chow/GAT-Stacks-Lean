/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Characteristic functions of explicit isotropic Gaussian densities -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The unnormalized Gaussian density is integrable at every center. -/
theorem integrable_exp_neg_mul_norm_sq (b : ℝ) (hb : 0 < b) (x : E) :
    Integrable (fun y : E => Real.exp (-b * ‖y - x‖ ^ 2)) := by
  have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (b : ℂ).re from hb) 0 (0 : E)).norm
  have hi₀ : Integrable (fun y : E => Real.exp (-b * ‖y‖ ^ 2)) := by
    simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re] using hi
  have hp := measurePreserving_add_right (volume : Measure E) (-x)
  have ht := hp.integrable_comp_of_integrable hi₀
  simpa only [Function.comp_def, sub_eq_add_neg] using ht

/-- The characteristic function of a scaled, translated Gaussian density.
The mass factor is retained explicitly rather than assuming normalization. -/
theorem charFun_withDensity_exp_neg_mul_norm_sq (b : ℝ) (hb : 0 < b)
    (c : ℝ) (hc : 0 ≤ c) (x w : E) :
    charFun ((volume : Measure E).withDensity
      (fun y => ENNReal.ofReal (c * Real.exp (-b * ‖y - x‖ ^ 2)))) w =
      (c : ℂ) * (Real.pi / (b : ℂ)) ^ ((Module.finrank ℝ E : ℂ) / 2) *
        Complex.exp (- (‖w‖ : ℂ) ^ 2 / (4 * b)) *
          Complex.exp ((inner ℝ x w : ℂ) * Complex.I) := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (mul_nonneg hc (Real.exp_pos _).le),
    Complex.real_smul]
  have he (y : E) :
      (↑(c * Real.exp (-b * ‖y - x‖ ^ 2)) : ℂ) *
        Complex.exp ((inner ℝ y w : ℂ) * Complex.I) =
      (c : ℂ) * Complex.exp (-(b : ℂ) * (‖y - x‖ : ℂ) ^ 2 +
        Complex.I * (inner ℝ w (y - x) : ℂ)) *
          Complex.exp ((inner ℝ x w : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add,
      mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right, real_inner_comm y w, real_inner_comm x w]
    push_cast
    ring
  simp_rw [he]
  rw [integral_mul_const, integral_const_mul,
    integral_sub_right_eq_self
      (fun z : E => Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2 +
        Complex.I * (inner ℝ w z : ℂ))) x,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (show 0 < (b : ℂ).re from hb)]
  simp only [Complex.I_sq, neg_one_mul]
  ring

end ProbabilityTheory
