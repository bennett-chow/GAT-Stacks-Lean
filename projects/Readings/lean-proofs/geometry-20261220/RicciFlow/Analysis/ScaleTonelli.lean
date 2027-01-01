/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleKernel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # The Tonelli step for the scale integral

For nonnegative measurable `H` and `f` on a σ-finite measure space, write
`Z_H(T) = ∫ H e^{-f/T} dμ`. Exchanging the order of integration (Tonelli) gives

`∫_4^∞ Z_H(T) T⁻² dT = ∫ H K(f) dμ`, where `K(y) = ∫_4^∞ e^{-y/T} T⁻² dT`,

as an identity of nonnegative extended-real integrals (`lintegral_scale_eq`). Since
`1/(4(1+y)) ≤ K(y) ≤ 5/(4(1+y))` (`scale_kernel_bounds`), the scale integral is finite
exactly when `H/(1+f)` is integrable (`scale_integral_lt_top_iff`).
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The scale kernel `K(y) = ∫_4^∞ e^{-y/T} T⁻² dT`. -/
private noncomputable def kern (y : ℝ) : ℝ := ∫ T in Ioi (4 : ℝ), Real.exp (-(y / T)) / T ^ 2

/-- The inner `T`-integral at a point: `∫_4^∞ h e^{-y/T} T⁻² dT = h K(y)` for `h, y ≥ 0`. -/
private lemma lintegral_T {h y : ℝ} (hh : 0 ≤ h) (hy : 0 ≤ y) :
    ∫⁻ T in Ioi (4 : ℝ), ENNReal.ofReal (h * Real.exp (-(y / T)) / T ^ 2) =
      ENNReal.ofReal (h * kern y) := by
  have hint : IntegrableOn (fun T : ℝ => h * (Real.exp (-(y / T)) / T ^ 2)) (Ioi 4) :=
    (scale_kernel_integrableOn hy).const_mul h
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (4 : ℝ))]
      fun T : ℝ => h * (Real.exp (-(y / T)) / T ^ 2) :=
    Filter.Eventually.of_forall fun T => by positivity
  simp_rw [mul_div_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn, integral_const_mul]
  rfl

/-- Tonelli for the scale integral: for nonnegative measurable `H` and `f`,
`∫_4^∞ (∫ H e^{-f/T} dμ) T⁻² dT = ∫ H K(f) dμ` as nonnegative integrals, where
`K(y) = ∫_4^∞ e^{-y/T} T⁻² dT`. -/
theorem lintegral_scale_eq [SFinite μ] {H f : X → ℝ} (hH : Measurable H) (hf : Measurable f)
    (hH0 : ∀ x, 0 ≤ H x) (hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ T in Ioi (4 : ℝ), ∫⁻ x, ENNReal.ofReal (H x * Real.exp (-(f x / T)) / T ^ 2) ∂μ =
      ∫⁻ x, ENNReal.ofReal
        (H x * ∫ T in Ioi (4 : ℝ), Real.exp (-(f x / T)) / T ^ 2) ∂μ := by
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun x => lintegral_T (hH0 x) (hf0 x)
  · apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    fun_prop

/-- The scale integral `∫_4^∞ (∫ H e^{-f/T} dμ) T⁻² dT` is finite exactly when
`H/(1+f)` is integrable, for nonnegative measurable `H` and `f`. -/
theorem scale_integral_lt_top_iff [SFinite μ] {H f : X → ℝ} (hH : Measurable H)
    (hf : Measurable f) (hH0 : ∀ x, 0 ≤ H x) (hf0 : ∀ x, 0 ≤ f x) :
    (∫⁻ T in Ioi (4 : ℝ), ∫⁻ x, ENNReal.ofReal (H x * Real.exp (-(f x / T)) / T ^ 2) ∂μ) < ∞ ↔
      Integrable (fun x => H x / (1 + f x)) μ := by
  rw [lintegral_scale_eq hH hf hH0 hf0]
  have hg0 : 0 ≤ᵐ[μ] fun x => H x / (1 + f x) :=
    Filter.Eventually.of_forall fun x => div_nonneg (hH0 x) (by linarith [hf0 x])
  have hgm : AEStronglyMeasurable (fun x => H x / (1 + f x)) μ :=
    (hH.div (measurable_const.add hf)).aestronglyMeasurable
  rw [Integrable, and_iff_right hgm, hasFiniteIntegral_iff_ofReal hg0]
  -- pointwise comparison `H/(4(1+f)) ≤ H K(f) ≤ 5 H/(4(1+f))`
  have hb : ∀ x, H x / (1 + f x) / 4 ≤ H x * kern (f x) ∧
      H x * kern (f x) ≤ 5 / 4 * (H x / (1 + f x)) := by
    intro x
    obtain ⟨h1, h2⟩ := scale_kernel_bounds (hf0 x)
    have hpos : 0 < 1 + f x := by linarith [hf0 x]
    constructor
    · calc H x / (1 + f x) / 4 = H x * (1 / (4 * (1 + f x))) := by field_simp
        _ ≤ H x * kern (f x) := mul_le_mul_of_nonneg_left h1 (hH0 x)
    · calc H x * kern (f x) ≤ H x * (5 / (4 * (1 + f x))) :=
            mul_le_mul_of_nonneg_left h2 (hH0 x)
        _ = 5 / 4 * (H x / (1 + f x)) := by field_simp
  constructor
  · intro h
    have hle : ∫⁻ x, ENNReal.ofReal (H x / (1 + f x)) ∂μ ≤
        4 * ∫⁻ x, ENNReal.ofReal (H x * kern (f x)) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine lintegral_mono fun x => ?_
      have : H x / (1 + f x) = 4 * (H x / (1 + f x) / 4) := by ring
      rw [this, ENNReal.ofReal_mul (by norm_num)]
      simp only [ENNReal.ofReal_ofNat]
      gcongr
      exact (hb x).1
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofNat_lt_top h)
  · intro h
    have hle : ∫⁻ x, ENNReal.ofReal (H x * kern (f x)) ∂μ ≤
        ENNReal.ofReal (5 / 4) * ∫⁻ x, ENNReal.ofReal (H x / (1 + f x)) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hb x).2
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

end RicciFlow.Analysis
