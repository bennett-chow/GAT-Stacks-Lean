/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleTonelli

/-! # The real-valued converse of the Tonelli step

For nonnegative measurable `H` and `f` on a σ-finite measure space, write
`Z_H(T) = ∫ H e^{-f/T} dμ`. Convergence arguments produce integrability of the real
function `T ↦ Z_H(T)/T²` on `(4, ∞)`. When almost every slice `H e^{-f/T}` is integrable,
`ENNReal.ofReal (Z_H(T)/T²)` equals the nonnegative slice integral, so the scale integral of
`scale_integral_lt_top_iff` is finite and `H/(1+f)` is integrable
(`integrable_div_one_add_of_scale`).

The slice hypothesis cannot be dropped: Lean's Bochner integral of a non-integrable
function is `0`, so with `H = 1`, `f = 0` and Lebesgue measure on `ℝ` the function
`Z_H(T)/T²` vanishes identically while `H/(1+f) = 1` is not integrable.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If almost every slice `H e^{-f/T}` (`T > 4`) is integrable and the real function
`T ↦ (∫ H e^{-f/T} dμ)/T²` is integrable on `(4, ∞)`, then `H/(1+f)` is integrable,
for nonnegative measurable `H` and `f`. -/
theorem integrable_div_one_add_of_scale [SFinite μ] {H f : X → ℝ}
    (hH : Measurable H) (hf : Measurable f) (hH0 : ∀ x, 0 ≤ H x) (hf0 : ∀ x, 0 ≤ f x)
    (hslice : ∀ᵐ T ∂(volume.restrict (Ioi (4 : ℝ))),
      Integrable (fun x => H x * Real.exp (-(f x / T))) μ)
    (hscale : IntegrableOn
      (fun T : ℝ => (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 2) (Ioi 4)) :
    Integrable (fun x => H x / (1 + f x)) μ := by
  refine (scale_integral_lt_top_iff hH hf hH0 hf0).1 ?_
  set G : ℝ → ℝ := fun T => (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 2 with hGdef
  have hGn : 0 ≤ᵐ[volume.restrict (Ioi (4 : ℝ))] G :=
    Eventually.of_forall fun T => div_nonneg
      (integral_nonneg fun x => mul_nonneg (hH0 x) (Real.exp_pos _).le) (sq_nonneg T)
  -- on almost every slice, `ofReal (G T)` is the nonnegative slice integral
  have hae : (fun T => ∫⁻ x, ENNReal.ofReal (H x * Real.exp (-(f x / T)) / T ^ 2) ∂μ)
      =ᵐ[volume.restrict (Ioi (4 : ℝ))] fun T => ENNReal.ofReal (G T) := by
    filter_upwards [hslice] with T hT
    have hn : 0 ≤ᵐ[μ] fun x => H x * Real.exp (-(f x / T)) / T ^ 2 :=
      Eventually.of_forall fun x => div_nonneg
        (mul_nonneg (hH0 x) (Real.exp_pos _).le) (sq_nonneg T)
    rw [← ofReal_integral_eq_lintegral_ofReal (hT.div_const _) hn, integral_div]
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hscale hGn]
  exact ENNReal.ofReal_lt_top

end RicciFlow.Analysis
