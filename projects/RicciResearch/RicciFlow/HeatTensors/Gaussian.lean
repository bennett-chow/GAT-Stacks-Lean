/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.GaussianHeatKernel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gaussian score and transport moments

The measure is the existing Euclidean heat measure `N(x, 2τ I)` from the
Bamler II development. We compute the logarithmic source variation, score
moments and inverse-potential pairing. The geometric weighted-operator
realization is a separate step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace NNReal

namespace RicciFlow.HeatTensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear Gaussian transport potential, centered at the source. -/
def gaussianPotential (x v y : E) : ℝ := ⟪v, y - x⟫_ℝ

/-- The explicit Gaussian source-score formula at a positive time gap. -/
def gaussianScore (τ : ℝ≥0) (x v y : E) : ℝ := gaussianPotential x v y / (2 * τ)

/-- The usual Euclidean heat-kernel density at a positive scale. -/
def gaussianHeatDensity (τ : ℝ≥0) (x y : E) : ℝ :=
  (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-‖y - x‖ ^ 2 / (4 * τ))

/-- The explicit score is the actual logarithmic source variation of the density. -/
theorem gaussianScore_hasDerivAt (τ : ℝ≥0) (hτ : 0 < τ) (x v y : E) :
    HasDerivAt (fun ε : ℝ => Real.log (gaussianHeatDensity τ (x + ε • v) y))
      (gaussianScore τ x v y) 0 := by
  have ht : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hp : 0 < (4 * Real.pi * (τ : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have heq : (fun ε : ℝ => Real.log (gaussianHeatDensity τ (x + ε • v) y)) =
      fun ε => Real.log ((4 * Real.pi * (τ : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2)) +
        -‖y - (x + ε • v)‖ ^ 2 / (4 * τ) := by
    funext ε
    rw [gaussianHeatDensity, Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [heq]
  have hd := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).const_sub y
  have hs := ((hd.norm_sq.neg).div_const (4 * (τ : ℝ))).const_add
    (Real.log ((4 * Real.pi * (τ : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2)))
  convert hs using 1
  · rfl
  · simp only [gaussianScore, gaussianPotential, id_eq, one_smul, zero_smul,
      add_zero, inner_neg_right, real_inner_comm]
    field_simp
    ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The prescribed potential has zero heat-measure mean. -/
theorem gaussianPotential_centered (τ : ℝ≥0) (x v : E) :
    (∫ y, gaussianPotential x v y ∂gaussianHeatMeasure τ x) = 0 := by
  rw [integral_gaussianHeatMeasure τ x (by unfold gaussianPotential; fun_prop)]
  simp only [gaussianPotential, add_sub_cancel_left, real_inner_smul_right]
  rw [integral_const_mul]
  have h := integral_strongDual_stdGaussian (innerSL ℝ v)
  simpa using congrArg (fun r : ℝ => Real.sqrt (2 * τ) * r) h

/-- The exact covariance of the centered Gaussian linear potentials. -/
theorem gaussianPotential_product (τ : ℝ≥0) (x v w : E) :
    (∫ y, gaussianPotential x v y * gaussianPotential x w y ∂gaussianHeatMeasure τ x) =
      (2 * τ) * ⟪v, w⟫_ℝ := by
  have hm : (∫ z, ⟪v, z⟫_ℝ * ⟪w, z⟫_ℝ ∂stdGaussian E) = ⟪v, w⟫_ℝ := by
    have hc := covarianceBilin_apply
      (μ := stdGaussian E) IsGaussian.memLp_two_id v w
    have hz : (∫ z, id z ∂stdGaussian E) = 0 := integral_id_stdGaussian
    rw [hz, covarianceBilin_stdGaussian] at hc
    simpa only [sub_zero] using hc.symm.trans (innerSL_apply_apply ℝ v w)
  rw [integral_gaussianHeatMeasure τ x (by unfold gaussianPotential; fun_prop)]
  simp only [gaussianPotential, add_sub_cancel_left, real_inner_smul_right]
  simp_rw [show ∀ a b c : ℝ, (a * b) * (a * c) = a ^ 2 * (b * c) by intros; ring]
  rw [integral_const_mul, hm, Real.sq_sqrt (by positivity)]

/-- The source score is centered under the same actual Gaussian heat measure. -/
theorem gaussianScore_centered (τ : ℝ≥0) (x v : E) :
    (∫ y, gaussianScore τ x v y ∂gaussianHeatMeasure τ x) = 0 := by
  simp only [gaussianScore, integral_div, gaussianPotential_centered, zero_div]

/-- The raw Fisher integral equals the Euclidean metric divided by `2τ`. -/
theorem gaussianScore_product (τ : ℝ≥0) (hτ : 0 < τ) (x v w : E) :
    (∫ y, gaussianScore τ x v y * gaussianScore τ x w y ∂gaussianHeatMeasure τ x) =
      ⟪v, w⟫_ℝ / (2 * τ) := by
  simp only [gaussianScore, div_mul_div_comm, ← pow_two, integral_div,
    gaussianPotential_product]
  have ht : (2 * (τ : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (NNReal.coe_pos.mpr hτ).ne'
  field_simp

/-- The normalized Fisher tensor is exactly the Euclidean metric. -/
theorem gaussian_normalizedFisher (τ : ℝ≥0) (hτ : 0 < τ) (x v w : E) :
    (2 * τ) * (∫ y, gaussianScore τ x v y * gaussianScore τ x w y
      ∂gaussianHeatMeasure τ x) = ⟪v, w⟫_ℝ := by
  rw [gaussianScore_product τ hτ]
  have ht : (2 * (τ : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (NNReal.coe_pos.mpr hτ).ne'
  field_simp

/-- The score-potential pairing equals the Euclidean metric. -/
theorem gaussianScore_potential (τ : ℝ≥0) (hτ : 0 < τ) (x v w : E) :
    (∫ y, gaussianScore τ x v y * gaussianPotential x w y ∂gaussianHeatMeasure τ x) =
      ⟪v, w⟫_ℝ := by
  simp only [gaussianScore, div_mul_eq_mul_div, integral_div, gaussianPotential_product]
  have ht : (2 * (τ : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (NNReal.coe_pos.mpr hτ).ne'
  field_simp

end RicciFlow.HeatTensors
