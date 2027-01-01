/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianProfile
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! # Gaussian profile calculus and differentiation under the integral -/
open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal Topology
namespace Bamler
/-- The maximal derivative of the normalized Gaussian profile. -/
noncomputable def gaussianSlope : NNReal :=
  ⟨(Real.sqrt (4 * Real.pi))⁻¹, by positivity⟩
/-- The Gaussian profile has a strictly positive slope at zero. -/
theorem gaussianSlope_pos : 0 < gaussianSlope := by
  change (0 : ℝ) < (Real.sqrt (4 * Real.pi))⁻¹
  positivity
/-- The norm of the Gaussian profile derivative is bounded by its value at zero. -/
theorem norm_deriv_gaussianProfile_le (x : ℝ) :
    ‖(Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(x^2)/4)‖ ≤
      (gaussianSlope : ℝ) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(x^2)/4) ≤
    (Real.sqrt (4 * Real.pi))⁻¹
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))
/-- The normalized Gaussian profile is globally Lipschitz with its maximal derivative. -/
theorem lipschitzWith_gaussianProfile : LipschitzWith gaussianSlope gaussianProfile := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun x => (hasDerivAt_gaussianProfile x).differentiableAt)
  intro x
  rw [(hasDerivAt_gaussianProfile x).deriv]
  exact_mod_cast norm_deriv_gaussianProfile_le x
/-- Differentiating the scaled Gaussian profile under any finite measure gives its slope at
zero times the integral; only integrability of u is required. -/
theorem hasDerivAt_integral_gaussianProfile_mul_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u)
    (hi : Integrable u μ) :
    HasDerivAt (fun ε : ℝ => ∫ x, gaussianProfile (ε * u x) ∂μ)
      ((gaussianSlope : ℝ) * ∫ x, u x ∂μ) 0 := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := (univ : Set ℝ)) (x₀ := 0)
    (F := fun ε x => gaussianProfile (ε * u x))
    (F' := fun ε x => ((Real.sqrt (4 * Real.pi))⁻¹ *
      Real.exp (-((ε*u x)^2)/4)) * u x)
    (bound := fun x => (gaussianSlope : ℝ) * ‖u x‖)
    (Filter.univ_mem)
    (Filter.Eventually.of_forall (fun ε =>
      (continuous_gaussianProfile.measurable.comp (measurable_const.mul hu)).aestronglyMeasurable))
    (by simp)
    (by fun_prop)
    (Filter.Eventually.of_forall (fun x ε _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_deriv_gaussianProfile_le _) (norm_nonneg _)))
    (hi.norm.const_mul _)
    (Filter.Eventually.of_forall (fun x ε _ =>
      (hasDerivAt_gaussianProfile (ε*u x)).comp ε
        (by simpa using (hasDerivAt_id ε).mul_const (u x))))
  simpa only [gaussianSlope, NNReal.coe_mk, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
    neg_zero, zero_div, Real.exp_zero, mul_one, integral_const_mul] using! hd.2
end Bamler
