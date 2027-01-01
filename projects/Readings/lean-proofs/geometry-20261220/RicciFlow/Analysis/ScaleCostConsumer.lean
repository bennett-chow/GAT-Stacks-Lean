/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.AlmostMonotoneScale
import RicciFlow.Analysis.ScaleTonelliReal

/-! # The limit and the weighted integrability from the derivative inequality

Let `p, f ≥ 0` be measurable on a σ-finite measure space and write
`Z_p(T) = ∫ p e^{-f/T} dμ`. Suppose `Y ≥ 0` is differentiable on `(4, ∞)`, right continuous
at `4`, and `Y' ≤ e - d · Z_p(T)/T²` there, with `d > 0` and `e` integrable on `(4, ∞)`.
If almost every Gaussian slice `p e^{-f/T}` (`T > 4`) is integrable, then `Y` has a
nonnegative limit at `∞` and `p/(1+f)` is integrable.

This combines step 1, `tendsto_and_integrableOn_div_sq` (with `P = Z_p`), and step 2,
`integrable_div_one_add_of_scale`. The only new ingredient is measurability of `Z_p`, from
`StronglyMeasurable.integral_prod_right`.

Motivation: on the volume dichotomy page, in the paragraph after (3.4), `Y = Z_F/T`.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The Gaussian integral `T ↦ ∫ p e^{-f/T} dμ` is measurable in `T`. -/
theorem measurable_gaussian_integral [SFinite μ] {p f : X → ℝ} (hp : Measurable p)
    (hf : Measurable f) :
    Measurable fun T : ℝ => ∫ x, p x * Real.exp (-(f x / T)) ∂μ := by
  have h : StronglyMeasurable
      (Function.uncurry fun (T : ℝ) (x : X) => p x * Real.exp (-(f x / T))) := by
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (StronglyMeasurable.integral_prod_right h).measurable

/-- If `Y ≥ 0` on `(4, ∞)`, right continuous at `4`, satisfies
`Y' ≤ e - d · (∫ p e^{-f/T} dμ)/T²` with `d > 0` and `e` integrable, and almost every slice
`p e^{-f/T}` is integrable, then `Y` has a nonnegative limit and `p/(1+f)` is integrable. -/
theorem tendsto_and_integrable_div_one_add [SFinite μ] {Y Y' e : ℝ → ℝ} {p f : X → ℝ}
    {d : ℝ} (hp : Measurable p) (hf : Measurable f) (hp0 : ∀ x, 0 ≤ p x)
    (hf0 : ∀ x, 0 ≤ f x) (hd0 : 0 < d) (hd : ∀ T ∈ Ioi (4 : ℝ), HasDerivAt Y (Y' T) T)
    (hc : ContinuousWithinAt Y (Ici 4) 4)
    (hle : ∀ T ∈ Ioi (4 : ℝ),
      Y' T ≤ e T - d * ((∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2))
    (he : IntegrableOn e (Ioi 4)) (hY0 : ∀ T ∈ Ioi (4 : ℝ), 0 ≤ Y T)
    (hslice : ∀ᵐ T ∂(volume.restrict (Ioi (4 : ℝ))),
      Integrable (fun x => p x * Real.exp (-(f x / T))) μ) :
    (∃ L, 0 ≤ L ∧ Tendsto Y atTop (𝓝 L)) ∧ Integrable (fun x => p x / (1 + f x)) μ := by
  have hZ0 : ∀ T ∈ Ioi (4 : ℝ), 0 ≤ ∫ x, p x * Real.exp (-(f x / T)) ∂μ := fun _ _ =>
    integral_nonneg fun x => mul_nonneg (hp0 x) (Real.exp_pos _).le
  obtain ⟨hL, hint⟩ := tendsto_and_integrableOn_div_sq hd0 hd hc hle he
    (measurable_gaussian_integral hp hf) hZ0 hY0
  exact ⟨hL, integrable_div_one_add_of_scale hp hf hp0 hf0 hslice hint⟩

end RicciFlow.Analysis
