/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.GaussianGrowthBound

/-! # Uniform rescaled Gaussian tails for actual measures -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The normalized Gaussian is integrable under actual polynomial-exponential
ball growth at every positive radius, with no assumption on sphere measure. -/
theorem integrable_scaled_gaussian_of_ball_growth
    (μ : Measure X) (p : X) (n : ℕ) {C D c s S : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hs : 0 < s) (hsS : s ≤ S)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤
      ENNReal.ofReal (C * r ^ n * Real.exp (D * r))) :
    Integrable (fun x => (s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) μ := by
  refine ⟨(by fun_prop : Continuous
    (fun x => (s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2)))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => by positivity))]
  exact (lintegral_scaled_gaussian_le_of_ball_growth μ p n hC hD hc hs hsS hball).trans_lt
    ENNReal.ofReal_lt_top

/-- A quantitative uniform tail bound obtained by splitting the Gaussian into
two equal factors. The constant is independent of the actual measure and scale. -/
theorem lintegral_scaled_gaussian_tail_le
    (μ : Measure X) (p : X) (n : ℕ) {C D c s S A : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hs : 0 < s) (hsS : s ≤ S)
    (hA : 0 ≤ A)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤
      ENNReal.ofReal (C * r ^ n * Real.exp (D * r))) :
    ∫⁻ x in (Metric.ball p (A * s))ᶜ,
      ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ∂μ ≤
        ENNReal.ofReal (Real.exp (-A ^ 2 / (2 * c)) * gaussianGrowthBound n C D (2 * c) S) := by
  have hpoint (x : X) (hx : x ∈ (Metric.ball p (A * s))ᶜ) :
      ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-A ^ 2 / (2 * c))) *
          ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2))) := by
    have hd : A * s ≤ dist p x := by
      simpa only [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] using hx
    have hd' : A ≤ dist p x / s := (le_div_iff₀ hs).mpr hd
    have hexp : Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2)) ≤
        Real.exp (-A ^ 2 / (2 * c)) := by
      apply Real.exp_le_exp.mpr
      rw [show -dist p x ^ 2 / ((2 * c) * s ^ 2) = -(dist p x / s) ^ 2 / (2 * c) by ring]
      exact div_le_div_of_nonneg_right
        (neg_le_neg ((sq_le_sq₀ hA (div_nonneg dist_nonneg hs.le)).mpr hd')) (by positivity)
    have heq : Real.exp (-dist p x ^ 2 / (c * s ^ 2)) =
        Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2)) *
          Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [heq]
    calc
      _ = Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2)) *
          ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)
  calc
    _ ≤ ∫⁻ x in (Metric.ball p (A * s))ᶜ,
        ENNReal.ofReal (Real.exp (-A ^ 2 / (2 * c))) *
          ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2))) ∂μ :=
      setLIntegral_mono (by fun_prop) hpoint
    _ = ENNReal.ofReal (Real.exp (-A ^ 2 / (2 * c))) *
        ∫⁻ x in (Metric.ball p (A * s))ᶜ,
          ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2))) ∂μ := by
      rw [lintegral_const_mul _ (by fun_prop)]
    _ ≤ ENNReal.ofReal (Real.exp (-A ^ 2 / (2 * c))) *
        ∫⁻ x, ENNReal.ofReal ((s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / ((2 * c) * s ^ 2))) ∂μ :=
      mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ ENNReal.ofReal (Real.exp (-A ^ 2 / (2 * c))) *
        ENNReal.ofReal (gaussianGrowthBound n C D (2 * c) S) :=
      mul_le_mul_right (lintegral_scaled_gaussian_le_of_ball_growth μ p n hC hD
        (by positivity) hs hsS hball) _
    _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

/-- The corresponding ordinary integral has the same uniform quantitative bound. -/
theorem integral_scaled_gaussian_tail_le
    (μ : Measure X) (p : X) (n : ℕ) {C D c s S A : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 < c) (hs : 0 < s) (hsS : s ≤ S)
    (hA : 0 ≤ A)
    (hball : ∀ r : ℝ, 0 < r → μ (Metric.ball p r) ≤
      ENNReal.ofReal (C * r ^ n * Real.exp (D * r))) :
    ∫ x in (Metric.ball p (A * s))ᶜ,
      (s ^ n)⁻¹ * Real.exp (-dist p x ^ 2 / (c * s ^ 2)) ∂μ ≤
        Real.exp (-A ^ 2 / (2 * c)) * gaussianGrowthBound n C D (2 * c) S := by
  have hB : 0 ≤ gaussianGrowthBound n C D (2 * c) S := by
    unfold gaussianGrowthBound
    exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
      (tsum_nonneg fun k => (Real.exp_pos _).le)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x => by positivity))
    (integrable_scaled_gaussian_of_ball_growth μ p n hC hD hc hs hsS hball).restrict.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_scaled_gaussian_tail_le μ p n hC hD hc hs hsS hA hball)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le hB))

end RicciFlow.Analysis.Integration
