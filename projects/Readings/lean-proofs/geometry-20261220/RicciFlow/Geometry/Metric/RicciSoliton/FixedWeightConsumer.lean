/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleCostEventual
import RicciFlow.Geometry.Metric.RicciSoliton.FixedWeightLimit

/-! # The scale inequality and the fixed-weight step, combined

Let `p, f ≥ 0` be measurable on a σ-finite measure space and write
`P(T) = ∫ p e^{-f/T} dμ` for the Gaussian integral of the loss `p`. Suppose that, for all
large `T`, `Y(T) = F(T)/T` is differentiable with `Y' ≤ e - d · P/T²`, where `d > 0` and `e`
is integrable near `∞`, that `F ≥ 0`, and that the slices `p e^{-f/T}` are integrable at
arbitrarily large scales. Suppose also the coarse mass bound, the Cauchy–Schwarz bound, the
signed decomposition of `R/2` and the trace identity of the fixed-weight step.

Then `p/(1+f)` is integrable, and there is one `L ≥ 0` with `F/T → L`, `R/T → 2L` and
`Z/T → 2L`.

* `tendsto_and_sublinear_of_eventually` gives the limit `L ≥ 0` of `Y`, the spatial cost
  and `P(T)/T → 0`.
* `fixed_weight_gaussian` turns these into the two Gaussian limits.

The error `e`, the differential inequality, the slice hypothesis, the geometric estimates
and the trace identity are inputs; the specialization of `e` is a separate step.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Combined application of the scale inequality and the fixed-weight step. If, for all
large `T`, `F(T)/T` is differentiable with derivative at most
`e(T) - d · (∫ p e^{-f/T} dμ)/T²` (`d > 0`, `e` integrable near `∞`) and `F ≥ 0`, the
slices are integrable at arbitrarily large scales, and the bounds and trace identity of
`fixed_weight_gaussian` hold with loss `P(t) = ∫ p e^{-f/t} dμ`, then `p/(1+f)` is
integrable and, for one `L ≥ 0`, `F/T → L`, `R/T → 2L` and `Z/T → 2L`. -/
theorem gaussian_limits_of_scale_cost [SFinite μ] {Z R F D G e : ℝ → ℝ} {p f : X → ℝ}
    {C d : ℝ} (hp : Measurable p) (hf : Measurable f) (hp0 : ∀ x, 0 ≤ p x)
    (hf0 : ∀ x, 0 ≤ f x) (hC : 0 < C) (hd0 : 0 < d)
    (hY : ∀ᶠ T in atTop, HasDerivAt (fun t => F t / t) (G T) T ∧
      G T ≤ e T - d * ((∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2) ∧ 0 ≤ F T)
    (he : IntegrableAtFilter e atTop)
    (hslice : ∃ᶠ T in atTop, Integrable (fun x => p x * Real.exp (-(f x / T))) μ)
    (hb : ∀ᶠ t in atTop, 0 ≤ Z t ∧
      Z t ≤ C * (F t + ∫ x, p x * Real.exp (-(f x / t)) ∂μ) ∧
      D t ^ 2 ≤ Z t * ∫ x, p x * Real.exp (-(f x / t)) ∂μ ∧
      |R t / 2 - F t - D t| ≤ C * ∫ x, p x * Real.exp (-(f x / t)) ∂μ)
    (hd : ∀ᶠ t in atTop, HasDerivAt Z ((2 * Z t - (1 - t⁻¹) * R t) / t) t) :
    Integrable (fun x => p x / (1 + f x)) μ ∧ ∃ L, 0 ≤ L ∧
      Tendsto (fun t => F t / t) atTop (𝓝 L) ∧
      Tendsto (fun t => R t / t) atTop (𝓝 (2 * L)) ∧
      Tendsto (fun t => Z t / t) atTop (𝓝 (2 * L)) := by
  have hY' : ∀ᶠ T in atTop, HasDerivAt (fun t => F t / t) (G T) T ∧
      G T ≤ e T - d * ((∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2) ∧
      0 ≤ (fun t => F t / t) T := by
    filter_upwards [hY, eventually_gt_atTop 0] with T ⟨h1, h2, h3⟩ hT
    exact ⟨h1, h2, div_nonneg h3 hT.le⟩
  obtain ⟨⟨L, hL0, hL⟩, hw, hP⟩ :=
    RicciFlow.Analysis.tendsto_and_sublinear_of_eventually hp hf hp0 hf0 hd0 hY' he hslice
  have hb' : ∀ᶠ t in atTop, 0 ≤ Z t ∧ 0 ≤ ∫ x, p x * Real.exp (-(f x / t)) ∂μ ∧
      Z t ≤ C * (F t + ∫ x, p x * Real.exp (-(f x / t)) ∂μ) ∧
      D t ^ 2 ≤ Z t * ∫ x, p x * Real.exp (-(f x / t)) ∂μ ∧
      |R t / 2 - F t - D t| ≤ C * ∫ x, p x * Real.exp (-(f x / t)) ∂μ := by
    filter_upwards [hb] with t ⟨h1, h2, h3, h4⟩
    exact ⟨h1, integral_nonneg fun x => mul_nonneg (hp0 x) (Real.exp_pos _).le, h2, h3, h4⟩
  obtain ⟨hR, hZ⟩ := fixed_weight_gaussian Z R F
    (fun t => ∫ x, p x * Real.exp (-(f x / t)) ∂μ) D C L hC hL hP hb' hd
  exact ⟨hw, L, hL0, hL, hR, hZ⟩

end RicciFlow.Geometry.QuadraticDensity
