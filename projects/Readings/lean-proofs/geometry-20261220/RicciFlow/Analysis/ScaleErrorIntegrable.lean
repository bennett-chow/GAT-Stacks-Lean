/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleTonelli
import Mathlib.MeasureTheory.Integral.Prod

/-! # The quadratic scale integral, real-valued forward direction

For nonnegative measurable `H` and `f` on an s-finite measure space, write
`Z_H(T) = ∫ H e^{-f/T} dμ`. If `H/(1+f)` is integrable, then `T ↦ Z_H(T)/T²` is integrable
on `(4, ∞)`. This is the real-valued form of the forward direction of
`scale_integral_lt_top_iff`.

Nothing is assumed about the finiteness of the inner integrals: Lean's value of a
nonintegrable slice is `0`, which can only decrease the real function, and the comparison
`ofReal (Z_H(T)/T²) ≤ ∫⁻ ofReal (H e^{-f/T}/T²)` holds for every `T > 0`.

On the volume dichotomy page this makes the error `2 Z_{𝓔₀}(T)/T²` after (3.4) integrable
from the hypothesis `∫ 𝓔₀/(1+f) < ∞`.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Real
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If `H/(1+f)` is integrable, for nonnegative measurable `H` and `f`, then
`T ↦ (∫ H e^{-f/T} dμ)/T²` is integrable on `(4, ∞)`. -/
theorem integrableOn_scale_integral [SFinite μ] {H f : X → ℝ} (hH : Measurable H)
    (hf : Measurable f) (hH0 : ∀ x, 0 ≤ H x) (hf0 : ∀ x, 0 ≤ f x)
    (hI : Integrable (fun x => H x / (1 + f x)) μ) :
    IntegrableOn (fun T : ℝ => (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 2) (Ioi 4) := by
  set G : ℝ → ℝ := fun T => (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 2 with hGdef
  have hGm : StronglyMeasurable G := by
    have hU : StronglyMeasurable
        (Function.uncurry fun (T : ℝ) (x : X) => H x * Real.exp (-(f x / T))) := by
      apply Measurable.stronglyMeasurable
      fun_prop
    have hZ := hU.integral_prod_right (ν := μ)
    exact (hZ.measurable.div (measurable_id.pow_const 2)).stronglyMeasurable
  have hG0 : ∀ T ∈ Ioi (4 : ℝ), 0 ≤ G T := by
    intro T _
    have : 0 ≤ ∫ x, H x * Real.exp (-(f x / T)) ∂μ :=
      integral_nonneg fun x => mul_nonneg (hH0 x) (Real.exp_pos _).le
    simp only [hGdef]
    positivity
  have hpt : ∀ T ∈ Ioi (4 : ℝ), ENNReal.ofReal (G T) ≤
      ∫⁻ x, ENNReal.ofReal (H x * Real.exp (-(f x / T)) / T ^ 2) ∂μ := by
    intro T _
    have hGT : G T = ∫ x, H x * Real.exp (-(f x / T)) / T ^ 2 ∂μ := by
      simp only [hGdef]
      rw [integral_div]
    rw [hGT, integral_eq_lintegral_of_nonneg_ae]
    · exact ENNReal.ofReal_toReal_le
    · exact Eventually.of_forall fun x => by have := hH0 x; positivity
    · exact (by fun_prop : Measurable fun x => H x * Real.exp (-(f x / T)) / T ^ 2)
        |>.aestronglyMeasurable
  have hlin : ∫⁻ T in Ioi (4 : ℝ), ENNReal.ofReal (G T) < ∞ :=
    lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hpt)
      ((scale_integral_lt_top_iff hH hf hH0 hf0).2 hI)
  have hGn : 0 ≤ᵐ[volume.restrict (Ioi (4 : ℝ))] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT using hG0 T hT
  refine ⟨hGm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hGn]
  exact hlin

end RicciFlow.Analysis
