/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.CompactIntegrationByParts
import RicciFlow.Analysis.Euclidean.GaussianConjugation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Integrated Gaussian conjugation identities on one compact support -/
set_option autoImplicit false
noncomputable section
open MeasureTheory InnerProductSpace
namespace RicciFlow.Analysis.Euclidean
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The explicit exponential volume density integrates as its real weight. -/
theorem integral_exp_density (a b : ℝ) (f : E → ℝ) :
    (∫ x, f x ∂(volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2))))) =
        ∫ x, Real.exp (-2 * (a + b * ‖x‖ ^ 2)) * f x := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- Exact mass identity for conjugation by the inverse square root density. -/
theorem integral_exp_conjugate_sq (a b : ℝ) (f : E → ℝ) :
    (∫ x, (f x * Real.exp (a + b * ‖x‖ ^ 2)) ^ 2 ∂(volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2))))) =
        ∫ x, f x ^ 2 := by
  rw [integral_exp_density]
  simp_rw [exp_weighted_sq]

private theorem integrable_square_moments {f : E → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) ∧
      Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) ∧
      Integrable (fun x => ‖x‖ ^ 2 * f x ^ 2) := by
  have hmassC : HasCompactSupport (fun x => f x ^ 2) :=
    hc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  refine ⟨(hf.pow 2).integrable_of_hasCompactSupport hmassC, ?_, ?_⟩
  · exact (Real.continuous_mul_log.comp (hf.pow 2)).integrable_of_hasCompactSupport
      (hmassC.comp_left (g := fun z : ℝ => z * Real.log z) (by simp))
  · exact ((continuous_norm.pow 2).mul (hf.pow 2)).integrable_of_hasCompactSupport
      hmassC.mul_left

/-- Exact entropy integral after Gaussian conjugation, including zeros. -/
theorem integral_exp_conjugate_sq_log {f : E → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (a b : ℝ) :
    (∫ x, (f x * Real.exp (a + b * ‖x‖ ^ 2)) ^ 2 *
      Real.log ((f x * Real.exp (a + b * ‖x‖ ^ 2)) ^ 2) ∂(volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2))))) =
      (∫ x, f x ^ 2 * Real.log (f x ^ 2)) + 2 * a * (∫ x, f x ^ 2) +
        2 * b * ∫ x, ‖x‖ ^ 2 * f x ^ 2 := by
  rw [integral_exp_density]
  simp_rw [exp_weighted_sq_log]
  obtain ⟨hmass, hent, hmom⟩ := integrable_square_moments hf hc
  have he (x) : f x ^ 2 * Real.log (f x ^ 2) + 2 * (a + b * ‖x‖ ^ 2) * f x ^ 2 =
      (f x ^ 2 * Real.log (f x ^ 2) + (2 * a) * f x ^ 2) +
        (2 * b) * (‖x‖ ^ 2 * f x ^ 2) := by ring
  simp_rw [he]
  rw [integral_add (f := fun x => f x ^ 2 * Real.log (f x ^ 2) + 2 * a * f x ^ 2)
      (g := fun x => (2 * b) * (‖x‖ ^ 2 * f x ^ 2))
      (hent.add (hmass.const_mul _)) (hmom.const_mul _),
    integral_add (f := fun x => f x ^ 2 * Real.log (f x ^ 2))
      (g := fun x => (2 * a) * f x ^ 2) hent (hmass.const_mul _),
    integral_const_mul, integral_const_mul]

/-- Exact energy integral after Gaussian conjugation. Compact-support
integration by parts supplies the dimension term. -/
theorem integral_exp_conjugate_gradient_sq {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (a b : ℝ) :
    (∫ x, ‖gradient (fun y => f y * Real.exp (a + b * ‖y‖ ^ 2)) x‖ ^ 2
      ∂(volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2))))) =
      (∫ x, ‖gradient f x‖ ^ 2) - 2 * b * (n : ℝ) * (∫ x, f x ^ 2) +
        4 * b ^ 2 * ∫ x, ‖x‖ ^ 2 * f x ^ 2 := by
  rw [integral_exp_density]
  simp_rw [exp_weighted_gradient_sq (hf.differentiable (by simp) _)]
  have hmom := (integrable_square_moments hf.continuous hc).2.2
  have hd := hf.continuous_fderiv (by simp)
  have henergy : Integrable (fun x => ‖gradient f x‖ ^ 2) := by
    have hs : HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
      (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
    have hi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
      (hd.norm.pow 2).integrable_of_hasCompactSupport hs
    simpa only [gradient, LinearIsometryEquiv.norm_map] using hi
  have hmix : Integrable (fun x => 2 * f x * fderiv ℝ f x x) := by
    have hh : Continuous (fun x => 2 * f x * fderiv ℝ f x x) := by fun_prop
    exact hh.integrable_of_hasCompactSupport (hc.mul_left.mul_right)
  have he (x) : ‖gradient f x‖ ^ 2 + 4 * b * f x * fderiv ℝ f x x +
      4 * b ^ 2 * ‖x‖ ^ 2 * f x ^ 2 =
      (‖gradient f x‖ ^ 2 + (2 * b) * (2 * f x * fderiv ℝ f x x)) +
        (4 * b ^ 2) * (‖x‖ ^ 2 * f x ^ 2) := by ring
  simp_rw [he]
  rw [integral_add (f := fun x => ‖gradient f x‖ ^ 2 +
      (2 * b) * (2 * f x * fderiv ℝ f x x))
      (g := fun x => (4 * b ^ 2) * (‖x‖ ^ 2 * f x ^ 2))
      (henergy.add (hmix.const_mul _)) (hmom.const_mul _),
    integral_add (f := fun x => ‖gradient f x‖ ^ 2)
      (g := fun x => (2 * b) * (2 * f x * fderiv ℝ f x x))
      henergy (hmix.const_mul _), integral_const_mul, integral_const_mul,
    integral_two_mul_self_fderiv hf hc]
  ring

end RicciFlow.Analysis.Euclidean
