/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleKernelCubic
import Mathlib.MeasureTheory.Integral.Prod

/-! # The cubic Tonelli step for the scale integral

For nonnegative measurable `H` and `f` on an s-finite measure space, write
`Z_H(T) = ∫ H e^{-f/T} dμ`. Exchanging the order of integration and using the cubic kernel
bound `∫_4^∞ e^{-y/T} T⁻³ dT ≤ 5/(1+y)²` (`scale_kernel_cubic`) gives

`∫_4^∞ 4 Z_H(T) T⁻³ dT ≤ 20 ∫ H/(1+f)² dμ`.

`lintegral_scale_cubic_le` states this for nonnegative extended-real integrals, with no
integrability assumption. `scale_integral_cubic` gives the real-valued form: if `H/(1+f)²` is
integrable, then `T ↦ 4 Z_H(T)/T³` is integrable on `(4, ∞)` with the same bound. Nothing is
assumed about the finiteness of the inner integrals `Z_H(T)`.

On the volume dichotomy page this controls the error term `4 Z_{SF}(T)/T³` after (3.4),
given the input `∫ SF/(1+f)² < ∞` of (2.6). Only an upper bound is needed there.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The inner `T`-integral at a point: for `h, y ≥ 0`,
`∫_4^∞ 4 h e^{-y/T} T⁻³ dT ≤ 20 h/(1+y)²`. -/
private lemma lintegral_T_cubic {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ∫⁻ T in Ioi (4 : ℝ), ENNReal.ofReal (4 * h * Real.exp (-(y / T)) / T ^ 3) ≤
      20 * ENNReal.ofReal (h / (1 + y) ^ 2) := by
  obtain ⟨hint, hle⟩ := scale_kernel_cubic hy
  have hint' : IntegrableOn (fun T : ℝ => (4 * h) * (Real.exp (-(y / T)) / T ^ 3)) (Ioi 4) :=
    hint.const_mul _
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (4 : ℝ))]
      fun T : ℝ => (4 * h) * (Real.exp (-(y / T)) / T ^ 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    have : (0 : ℝ) < T := by have : (4 : ℝ) < T := hT; linarith
    positivity
  simp_rw [mul_div_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal hint' hn, integral_const_mul]
  have h20 : (20 : ℝ≥0∞) = ENNReal.ofReal 20 := by simp
  rw [h20, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < (1 + y) ^ 2 := by positivity
  calc 4 * h * ∫ T in Ioi (4 : ℝ), Real.exp (-(y / T)) / T ^ 3
      ≤ 4 * h * (5 / (1 + y) ^ 2) := by gcongr
    _ = 20 * (h / (1 + y) ^ 2) := by ring

/-- The cubic Tonelli bound: for nonnegative measurable `H` and `f`,
`∫_4^∞ ∫ 4 H e^{-f/T} T⁻³ dμ dT ≤ 20 ∫ H/(1+f)² dμ` as nonnegative integrals. -/
theorem lintegral_scale_cubic_le [SFinite μ] {H f : X → ℝ} (hH : Measurable H)
    (hf : Measurable f) (hH0 : ∀ x, 0 ≤ H x) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ T in Ioi (4 : ℝ), ∫⁻ x, ENNReal.ofReal (4 * H x * Real.exp (-(f x / T)) / T ^ 3) ∂μ ≤
      20 * ∫⁻ x, ENNReal.ofReal (H x / (1 + f x) ^ 2) ∂μ := by
  rw [lintegral_lintegral_swap, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  · exact lintegral_mono fun x => lintegral_T_cubic (hH0 x) (hf0 x)
  · apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    fun_prop

/-- The cubic scale integral, real-valued form: if `H/(1+f)²` is integrable, then
`T ↦ 4 (∫ H e^{-f/T} dμ)/T³` is integrable on `(4, ∞)` and its integral is at most
`20 ∫ H/(1+f)² dμ`. -/
theorem scale_integral_cubic [SFinite μ] {H f : X → ℝ} (hH : Measurable H)
    (hf : Measurable f) (hH0 : ∀ x, 0 ≤ H x) (hf0 : ∀ x, 0 ≤ f x)
    (hI : Integrable (fun x => H x / (1 + f x) ^ 2) μ) :
    IntegrableOn (fun T : ℝ => 4 * (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 3) (Ioi 4) ∧
    ∫ T in Ioi (4 : ℝ), 4 * (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 3 ≤
      20 * ∫ x, H x / (1 + f x) ^ 2 ∂μ := by
  set G : ℝ → ℝ := fun T => 4 * (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 3 with hGdef
  -- measurability of `G`, from the inner integral of a jointly measurable function
  have hGm : StronglyMeasurable G := by
    have hU : StronglyMeasurable
        (Function.uncurry fun (T : ℝ) (x : X) => H x * Real.exp (-(f x / T))) := by
      apply Measurable.stronglyMeasurable
      fun_prop
    have hZ := hU.integral_prod_right (ν := μ)
    exact (((hZ.measurable.const_mul 4).div (measurable_id.pow_const 3))).stronglyMeasurable
  have hG0 : ∀ T ∈ Ioi (4 : ℝ), 0 ≤ G T := by
    intro T hT
    have : (0 : ℝ) < T := by have : (4 : ℝ) < T := hT; linarith
    have : 0 ≤ ∫ x, H x * Real.exp (-(f x / T)) ∂μ :=
      integral_nonneg fun x => mul_nonneg (hH0 x) (Real.exp_pos _).le
    simp only [hGdef]
    positivity
  -- pointwise: `ofReal (G T) ≤ ∫⁻ ofReal (4 H e^{-f/T}/T³)`
  have hpt : ∀ T ∈ Ioi (4 : ℝ), ENNReal.ofReal (G T) ≤
      ∫⁻ x, ENNReal.ofReal (4 * H x * Real.exp (-(f x / T)) / T ^ 3) ∂μ := by
    intro T hT
    have hT0 : (0 : ℝ) < T := by have : (4 : ℝ) < T := hT; linarith
    have hGT : G T = ∫ x, 4 * H x * Real.exp (-(f x / T)) / T ^ 3 ∂μ := by
      simp only [hGdef]
      simp_rw [mul_assoc, integral_div, integral_const_mul]
    rw [hGT, integral_eq_lintegral_of_nonneg_ae]
    · exact ENNReal.ofReal_toReal_le
    · exact Eventually.of_forall fun x => by have := hH0 x; positivity
    · exact (by fun_prop : Measurable fun x => 4 * H x * Real.exp (-(f x / T)) / T ^ 3)
        |>.aestronglyMeasurable
  have hlin : ∫⁻ T in Ioi (4 : ℝ), ENNReal.ofReal (G T) ≤
      ENNReal.ofReal (20 * ∫ x, H x / (1 + f x) ^ 2 ∂μ) := by
    have hg0 : 0 ≤ᵐ[μ] fun x => H x / (1 + f x) ^ 2 :=
      Eventually.of_forall fun x => by have := hH0 x; positivity
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal hI hg0]
    calc ∫⁻ T in Ioi (4 : ℝ), ENNReal.ofReal (G T)
        ≤ ∫⁻ T in Ioi (4 : ℝ),
            ∫⁻ x, ENNReal.ofReal (4 * H x * Real.exp (-(f x / T)) / T ^ 3) ∂μ :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ ≤ 20 * ∫⁻ x, ENNReal.ofReal (H x / (1 + f x) ^ 2) ∂μ :=
          lintegral_scale_cubic_le hH hf hH0 hf0
      _ = ENNReal.ofReal 20 * ∫⁻ x, ENNReal.ofReal (H x / (1 + f x) ^ 2) ∂μ := by simp
  have hGn : 0 ≤ᵐ[volume.restrict (Ioi (4 : ℝ))] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT using hG0 T hT
  have hGi : IntegrableOn G (Ioi 4) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hGn]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  refine ⟨hGi, ?_⟩
  have hnn : 0 ≤ 20 * ∫ x, H x / (1 + f x) ^ 2 ∂μ :=
    mul_nonneg (by norm_num) (integral_nonneg fun x => by have := hH0 x; positivity)
  rw [← ENNReal.ofReal_le_ofReal_iff hnn, ofReal_integral_eq_lintegral_ofReal hGi hGn]
  exact hlin

end RicciFlow.Analysis
