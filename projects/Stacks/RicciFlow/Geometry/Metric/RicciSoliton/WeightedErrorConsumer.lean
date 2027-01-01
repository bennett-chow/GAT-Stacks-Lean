/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleErrorIntegrable
import RicciFlow.Analysis.ScaleTonelliCubic
import RicciFlow.Geometry.Metric.RicciSoliton.FixedWeightConsumer

/-! # The combined application with the weighted errors after (3.4)

Let `p, f, 𝓔₀, H ≥ 0` be measurable on an s-finite measure space and write
`Z_u(T) = ∫ u e^{-f/T} dμ`. Suppose that, for all large `T`, `Y(T) = F(T)/T` is differentiable
with

`Y'(T) ≤ -d Z_p(T)/T² + 2 Z_{𝓔₀}(T)/T² + 4 Z_H(T)/T³`,

where `d > 0`, `F ≥ 0`, and that `𝓔₀/(1+f)` and `H/(1+f)²` are integrable. Suppose also the
slice hypothesis and the bounds and trace identity of the fixed-weight step, with loss `Z_p`.

Then `p/(1+f)` is integrable, and there is one `L ≥ 0` with `F/T → L`, `R/T → 2L` and
`Z/T → 2L`.

* `integrableOn_scale_integral` makes `Z_{𝓔₀}(T)/T²` integrable on `(4, ∞)`.
* `scale_integral_cubic` makes `4 Z_H(T)/T³` integrable on `(4, ∞)`.
* `gaussian_limits_of_scale_cost` then applies with the sum of the two errors.

On the volume dichotomy page, with spatial weight `W` and scalar curvature `S`, the cubic
input is the pointwise product `H(x) = S(x)W(x)` (the book's `SF`), while `F(T) = Z_W(T)` is the
scale function. The two weighted bounds are the hypothesis of
Proposition 3.1 and (2.6). The differential inequality, the slice hypothesis, the geometric
estimates and the trace identity are inputs.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Combined application with the weighted errors after (3.4). If, for all large `T`,
`F(T)/T` is differentiable with derivative at most
`-d Z_p(T)/T² + 2 Z_E(T)/T² + 4 Z_H(T)/T³` (`Z_u(T) = ∫ u e^{-f/T} dμ`, `d > 0`) and
`F ≥ 0`, where `E/(1+f)` and `H/(1+f)²` are integrable, the slices of `p` are integrable at
arbitrarily large scales, and the bounds and trace identity of `fixed_weight_gaussian` hold
with loss `Z_p`, then `p/(1+f)` is integrable and, for one `L ≥ 0`, `F/T → L`,
`R/T → 2L` and `Z/T → 2L`. -/
theorem gaussian_limits_of_weighted_errors [SFinite μ] {Z R F D G : ℝ → ℝ}
    {p f E H : X → ℝ} {C d : ℝ} (hp : Measurable p) (hf : Measurable f)
    (hp0 : ∀ x, 0 ≤ p x) (hf0 : ∀ x, 0 ≤ f x) (hC : 0 < C) (hd0 : 0 < d)
    (hE : Measurable E) (hH : Measurable H) (hE0 : ∀ x, 0 ≤ E x)
    (hH0 : ∀ x, 0 ≤ H x) (hEi : Integrable (fun x => E x / (1 + f x)) μ)
    (hHi : Integrable (fun x => H x / (1 + f x) ^ 2) μ)
    (hY : ∀ᶠ T in atTop, HasDerivAt (fun t => F t / t) (G T) T ∧
      G T ≤ -(d * ((∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2)) +
        2 * (∫ x, E x * Real.exp (-(f x / T)) ∂μ) / T ^ 2 +
        4 * (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 3 ∧ 0 ≤ F T)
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
  set e : ℝ → ℝ := fun T => 2 * (∫ x, E x * Real.exp (-(f x / T)) ∂μ) / T ^ 2 +
    4 * (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 3 with he_def
  have hq := (RicciFlow.Analysis.integrableOn_scale_integral hE hf hE0 hf0 hEi).const_mul 2
  have hc := (RicciFlow.Analysis.scale_integral_cubic hH hf hH0 hf0 hHi).1
  have hei : IntegrableOn e (Ioi 4) := by
    refine IntegrableOn.congr_fun (hq.add hc) (fun T _ => ?_) measurableSet_Ioi
    simp only [he_def, Pi.add_apply, mul_div_assoc]
  have he : IntegrableAtFilter e atTop := ⟨Ioi 4, Ioi_mem_atTop 4, hei⟩
  have hY' : ∀ᶠ T in atTop, HasDerivAt (fun t => F t / t) (G T) T ∧
      G T ≤ e T - d * ((∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2) ∧ 0 ≤ F T := by
    filter_upwards [hY] with T ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    simp only [he_def]
    linarith
  exact gaussian_limits_of_scale_cost hp hf hp0 hf0 hC hd0 hY' he hslice hb hd

end RicciFlow.Geometry.QuadraticDensity
