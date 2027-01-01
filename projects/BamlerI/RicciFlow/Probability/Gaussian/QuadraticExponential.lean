/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.QuadraticIntegral
import Mathlib.Probability.Moments.SubGaussian

/-!
# Quadratic exponential moments from subgaussian moment-generating functions

This proves ER-PROB-quadratic-exponential of the Bamler entropy revision.
Tonelli is applied to nonnegative extended integrals before target integrability
is deduced. The mean is always the actual integral. Zero quadratic coefficient,
zero subgaussian parameter and independent-sum parameter addition are retained.
No heat-kernel existence or pseudolocality result is used or supplied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal


namespace ProbabilityTheory

private theorem gaussian_mgf_mixture_polynomial (a b m v z : ℝ) (ha : 0 ≤ a) :
    m * (b + Real.sqrt (2 * a) * z) + v * (b + Real.sqrt (2 * a) * z) ^ 2 =
      (2 * a * v) * z ^ 2 + (Real.sqrt (2 * a) * (m + 2 * v * b)) * z +
        (m * b + v * b ^ 2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 2 * a by positivity)
  linear_combination v * z ^ 2 * hs

private theorem gaussian_mgf_mixture_exponent {a v : ℝ} (ha : 0 ≤ a)
    (hav : 4 * a * v < 1) (b m : ℝ) :
    m * b + v * b ^ 2 + (Real.sqrt (2 * a) * (m + 2 * v * b)) ^ 2 /
        (2 * (1 - 2 * (2 * a * v))) =
      (a * m ^ 2 + b * m + v * b ^ 2) / (1 - 4 * a * v) := by
  have hd : 1 - 4 * a * v ≠ 0 := by linarith
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * a by positivity)]
  have hden : 1 - 2 * (2 * a * v) = 1 - 4 * a * v := by ring
  rw [hden]
  generalize hD : 1 - 4 * a * v = D at hd ⊢
  field_simp
  rw [← hD]
  ring

private theorem integral_exp_gaussian_mgf_mixture {a v : ℝ} (ha : 0 ≤ a)
    (hav : 4 * a * v < 1) (b m : ℝ) :
    (∫ z, Real.exp (m * (b + Real.sqrt (2 * a) * z) +
      v * (b + Real.sqrt (2 * a) * z) ^ 2) ∂gaussianReal 0 1) =
      (Real.sqrt (1 - 4 * a * v))⁻¹ *
        Real.exp ((a * m ^ 2 + b * m + v * b ^ 2) / (1 - 4 * a * v)) := by
  simp_rw [gaussian_mgf_mixture_polynomial a b m v _ ha]
  rw [integral_exp_quadratic_standardGaussian (by nlinarith : 2 * (2 * a * v) < 1),
    gaussian_mgf_mixture_exponent ha hav]
  congr 3
  ring

private theorem integrable_exp_gaussian_mgf_mixture {a v : ℝ} (ha : 0 ≤ a)
    (hav : 4 * a * v < 1) (b m : ℝ) :
    Integrable (fun z => Real.exp (m * (b + Real.sqrt (2 * a) * z) +
      v * (b + Real.sqrt (2 * a) * z) ^ 2)) (gaussianReal 0 1) := by
  simp_rw [gaussian_mgf_mixture_polynomial a b m v _ ha]
  exact integrable_exp_quadratic_standardGaussian (by nlinarith) _ _

end ProbabilityTheory

namespace ProbabilityTheory

private theorem integrable_gaussian_linear_mixture (a b x : ℝ) :
    Integrable (fun z => Real.exp ((b + Real.sqrt (2 * a) * z) * x))
      (gaussianReal 0 1) := by
  convert (integrable_exp_mul_gaussianReal (μ := 0) (v := 1)
    (Real.sqrt (2 * a) * x)).const_mul (Real.exp (b * x)) using 1
  ext z
  rw [← Real.exp_add]
  congr 1
  ring

private theorem integral_gaussian_linear_mixture {a : ℝ} (ha : 0 ≤ a) (b x : ℝ) :
    (∫ z, Real.exp ((b + Real.sqrt (2 * a) * z) * x) ∂gaussianReal 0 1) =
      Real.exp (a * x ^ 2 + b * x) := by
  have he (z : ℝ) : (b + Real.sqrt (2 * a) * z) * x =
      0 * z ^ 2 + (Real.sqrt (2 * a) * x) * z + b * x := by ring
  simp_rw [he]
  rw [integral_exp_quadratic_standardGaussian (by norm_num : 2 * (0 : ℝ) < 1)]
  norm_num only [mul_zero, sub_zero, Real.sqrt_one, inv_one, one_mul]
  congr 1
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * a by positivity)]
  ring

private theorem lintegral_exp_quadratic_le_of_mgf
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {a v : ℝ} (hX : AEMeasurable X μ)
    (hi : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (m : ℝ) (hbnd : ∀ t : ℝ, (∫ ω, Real.exp (t * X ω) ∂μ) ≤
      Real.exp (m * t + v * t ^ 2)) (ha : 0 ≤ a) (hav : 4 * a * v < 1) (b : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω ^ 2 + b * X ω)) ∂μ) ≤
      ENNReal.ofReal ((Real.sqrt (1 - 4 * a * v))⁻¹ *
        Real.exp ((a * m ^ 2 + b * m + v * b ^ 2) / (1 - 4 * a * v))) := by
  have hmix (x : ℝ) :
      (∫⁻ z, ENNReal.ofReal (Real.exp ((b + Real.sqrt (2 * a) * z) * x))
        ∂gaussianReal 0 1) = ENNReal.ofReal (Real.exp (a * x ^ 2 + b * x)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian_linear_mixture a b x)
      (Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
      integral_gaussian_linear_mixture ha]
  calc
    _ = ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp ((b + Real.sqrt (2 * a) * z) * X ω))
        ∂gaussianReal 0 1 ∂μ := lintegral_congr (fun ω => (hmix (X ω)).symm)
    _ = ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (Real.exp ((b + Real.sqrt (2 * a) * z) * X ω))
        ∂μ ∂gaussianReal 0 1 := by
      apply lintegral_lintegral_swap
      exact ((aemeasurable_const.add
        (aemeasurable_const.mul measurable_snd.aemeasurable)).mul hX.comp_fst).exp.ennreal_ofReal
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (m * (b + Real.sqrt (2 * a) * z) +
        v * (b + Real.sqrt (2 * a) * z) ^ 2)) ∂gaussianReal 0 1 := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [← ofReal_integral_eq_lintegral_ofReal (hi (b + Real.sqrt (2 * a) * z))
        (Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
      exact ENNReal.ofReal_le_ofReal (hbnd _)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_gaussian_mgf_mixture ha hav b m)
        (Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
        integral_exp_gaussian_mgf_mixture ha hav]

end ProbabilityTheory

namespace ProbabilityTheory.HasSubgaussianMGF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {v : ℝ≥0}

private theorem integrable_of_centered {m : ℝ}
    (hX : HasSubgaussianMGF (fun ω => X ω - m) (2 * v) μ) : Integrable X μ := by
  convert hX.integrable.add (integrable_const m) using 1
  ext ω
  simp

omit [IsProbabilityMeasure μ] in
private theorem centered_linear_integrable {m : ℝ}
    (hX : HasSubgaussianMGF (fun ω => X ω - m) (2 * v) μ) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) μ := by
  convert (hX.integrable_exp_mul t).const_mul (Real.exp (t * m)) using 1
  ext ω
  rw [← Real.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure μ] in
private theorem centered_linear_bound {m : ℝ}
    (hX : HasSubgaussianMGF (fun ω => X ω - m) (2 * v) μ) (t : ℝ) :
    (∫ ω, Real.exp (t * X ω) ∂μ) ≤ Real.exp (m * t + v * t ^ 2) := by
  have he (ω : Ω) : Real.exp (t * X ω) =
      Real.exp (t * m) * Real.exp (t * (X ω - m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (hX.mgf_le t) (Real.exp_pos (t * m)).le
  simp only [mgf, NNReal.coe_mul, NNReal.coe_ofNat] at h
  convert h using 1
  rw [← Real.exp_add]
  congr 1
  ring

/-- The sharp quadratic exponential bound as a nonnegative extended integral.
The centered MGF uses the actual mean and Mathlib parameter 2v. -/
theorem lintegral_exp_quadratic_le
    (hX : HasSubgaussianMGF (fun ω => X ω - ∫ ω, X ω ∂μ) (2 * v) μ)
    {a : ℝ} (ha : 0 ≤ a) (hav : 4 * a * v < 1) (b : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (a * X ω ^ 2 + b * X ω)) ∂μ) ≤
      ENNReal.ofReal ((Real.sqrt (1 - 4 * a * v))⁻¹ *
        Real.exp ((a * (∫ ω, X ω ∂μ) ^ 2 + b * (∫ ω, X ω ∂μ) + v * b ^ 2) /
          (1 - 4 * a * v))) :=
  lintegral_exp_quadratic_le_of_mgf hX.integrable_of_centered.aemeasurable
    hX.centered_linear_integrable _ hX.centered_linear_bound ha hav b

/-- Genuine integrability deduced from the extended-integral quadratic bound. -/
theorem integrable_exp_quadratic
    (hX : HasSubgaussianMGF (fun ω => X ω - ∫ ω, X ω ∂μ) (2 * v) μ)
    {a : ℝ} (ha : 0 ≤ a) (hav : 4 * a * v < 1) (b : ℝ) :
    Integrable (fun ω => Real.exp (a * X ω ^ 2 + b * X ω)) μ := by
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (fun _ => (Real.exp_pos _).le))).2 ?_⟩
  · exact ((hX.integrable_of_centered.aemeasurable.pow_const 2).const_mul a |>.add
      (hX.integrable_of_centered.aemeasurable.const_mul b)).exp.aestronglyMeasurable
  · exact (hX.lintegral_exp_quadratic_le ha hav b).trans_lt ENNReal.ofReal_lt_top

/-- The sharp real quadratic exponential moment bound; integrability is proved separately. -/
theorem integral_exp_quadratic_le
    (hX : HasSubgaussianMGF (fun ω => X ω - ∫ ω, X ω ∂μ) (2 * v) μ)
    {a : ℝ} (ha : 0 ≤ a) (hav : 4 * a * v < 1) (b : ℝ) :
    (∫ ω, Real.exp (a * X ω ^ 2 + b * X ω) ∂μ) ≤
      (Real.sqrt (1 - 4 * a * v))⁻¹ *
        Real.exp ((a * (∫ ω, X ω ∂μ) ^ 2 + b * (∫ ω, X ω ∂μ) + v * b ^ 2) /
          (1 - 4 * a * v)) := by
  have h := hX.lintegral_exp_quadratic_le ha hav b
  rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_exp_quadratic ha hav b)
    (Eventually.of_forall (fun _ => (Real.exp_pos _).le))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- Independent variables add their actual means and centered Gaussian moment parameters. -/
theorem centered_add_of_indepFun {Y : Ω → ℝ} {w : ℝ≥0}
    (hX : HasSubgaussianMGF (fun ω => X ω - ∫ ω, X ω ∂μ) (2 * v) μ)
    (hY : HasSubgaussianMGF (fun ω => Y ω - ∫ ω, Y ω ∂μ) (2 * w) μ)
    (hXY : IndepFun X Y μ) :
    (∫ ω, X ω + Y ω ∂μ) = (∫ ω, X ω ∂μ) + (∫ ω, Y ω ∂μ) ∧
    HasSubgaussianMGF (fun ω => (X ω + Y ω) - ∫ ω, X ω + Y ω ∂μ) (2 * (v + w)) μ := by
  have hiX := hX.integrable_of_centered
  have hiY := hY.integrable_of_centered
  have hmean := integral_add hiX hiY
  refine ⟨hmean, ?_⟩
  have hind : IndepFun (fun ω => X ω - ∫ ω, X ω ∂μ)
      (fun ω => Y ω - ∫ ω, Y ω ∂μ) μ :=
    hXY.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  have h := hX.add_of_indepFun hY hind
  rw [← mul_add] at h
  apply h.congr
  apply Eventually.of_forall
  intro ω
  simp only [hmean]
  ring

end ProbabilityTheory.HasSubgaussianMGF
