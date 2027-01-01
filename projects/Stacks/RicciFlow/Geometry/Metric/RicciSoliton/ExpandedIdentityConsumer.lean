/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleErrorAlgebra
import RicciFlow.Geometry.Metric.RicciSoliton.WeightedErrorConsumer

/-! # The combined application from the expanded (3.4) identity

Let `p, f, E, H ≥ 0` be measurable on an s-finite measure space and write
`Z_u(T) = ∫ u e^{-f/T} dμ`. Suppose that, for all large `T`, `Y(T) = F(T)/T` is differentiable
with derivative `G(T)`, that `F(T) ≥ 0`, and that, for a term `Q(T)` with the signed bound
`Q(T) ≤ -d Z_p(T) + Z_E(T)`, the expanded identity

`(1 - 1/T) T² G(T) = Q(T) + (2 Z_H(T) - F(T))/T - Z_H(T)/T²`

holds. With the integrability and fixed-weight hypotheses of the weighted error consumer,
`p/(1+f)` is integrable and there is one `L ≥ 0` with `F/T → L`, `R/T → 2L` and `Z/T → 2L`.

* `le_scale_errors_of_expanded` gives, for `T ≥ 2`,
  `G ≤ -d Z_p/T² + 2 Z_E/T² + 4 Z_H/T³`. The slices of the nonnegative functions `p, E, H` are
  nonnegative, also when they are not integrable.
* `gaussian_limits_of_weighted_errors` then applies.

On the volume dichotomy page, with spatial weight `W` and scalar curvature `S`: `F = Z_W`,
`H(x) = S(x)W(x)`, `E = 𝓔₀`, `G = (Z_W/T)'`, and `Q` is the Gaussian pairing whose upper bound
is (3.2). The pairing bound, the expanded identity, the slice hypothesis, the geometric estimates
and the trace identity are inputs.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Combined application from the expanded (3.4) identity. If, for all large `T`, `F(T)/T` has
derivative `G(T)`, `F(T) ≥ 0`, `Q(T) ≤ -d Z_p(T) + Z_E(T)` and
`(1 - 1/T) T² G(T) = Q(T) + (2 Z_H(T) - F(T))/T - Z_H(T)/T²` (`Z_u(T) = ∫ u e^{-f/T} dμ`,
`d > 0`), where `E/(1+f)` and `H/(1+f)²` are integrable, the slices of `p` are integrable at
arbitrarily large scales, and the bounds and trace identity of `fixed_weight_gaussian` hold with
loss `Z_p`, then `p/(1+f)` is integrable and, for one `L ≥ 0`, `F/T → L`, `R/T → 2L` and
`Z/T → 2L`. -/
theorem gaussian_limits_of_expanded_identity [SFinite μ] {Z R F D G Q : ℝ → ℝ}
    {p f E H : X → ℝ} {C d : ℝ} (hp : Measurable p) (hf : Measurable f)
    (hp0 : ∀ x, 0 ≤ p x) (hf0 : ∀ x, 0 ≤ f x) (hC : 0 < C) (hd0 : 0 < d)
    (hE : Measurable E) (hH : Measurable H) (hE0 : ∀ x, 0 ≤ E x)
    (hH0 : ∀ x, 0 ≤ H x) (hEi : Integrable (fun x => E x / (1 + f x)) μ)
    (hHi : Integrable (fun x => H x / (1 + f x) ^ 2) μ)
    (hY : ∀ᶠ T in atTop, HasDerivAt (fun t => F t / t) (G T) T ∧
      Q T ≤ -(d * ∫ x, p x * Real.exp (-(f x / T)) ∂μ) +
        ∫ x, E x * Real.exp (-(f x / T)) ∂μ ∧
      (1 - 1 / T) * T ^ 2 * G T = Q T +
        (2 * (∫ x, H x * Real.exp (-(f x / T)) ∂μ) - F T) / T -
        (∫ x, H x * Real.exp (-(f x / T)) ∂μ) / T ^ 2 ∧ 0 ≤ F T)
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
  refine gaussian_limits_of_weighted_errors (G := G) hp hf hp0 hf0 hC hd0 hE hH hE0 hH0 hEi hHi ?_
    hslice hb hd
  filter_upwards [hY, eventually_ge_atTop (2 : ℝ)] with T ⟨h1, hQ, hG, hF⟩ hT
  refine ⟨h1, ?_, hF⟩
  have hP0 : 0 ≤ ∫ x, p x * Real.exp (-(f x / T)) ∂μ :=
    integral_nonneg fun x => mul_nonneg (hp0 x) (Real.exp_pos _).le
  have hE0' : 0 ≤ ∫ x, E x * Real.exp (-(f x / T)) ∂μ :=
    integral_nonneg fun x => mul_nonneg (hE0 x) (Real.exp_pos _).le
  have hH0' : 0 ≤ ∫ x, H x * Real.exp (-(f x / T)) ∂μ :=
    integral_nonneg fun x => mul_nonneg (hH0 x) (Real.exp_pos _).le
  have hQ' : Q T ≤ -d * (∫ x, p x * Real.exp (-(f x / T)) ∂μ) +
      ∫ x, E x * Real.exp (-(f x / T)) ∂μ := by
    rw [neg_mul]; exact hQ
  have key := RicciFlow.Analysis.le_scale_errors_of_expanded hT hd0.le hP0 hE0' hH0' hF hQ' hG
  have e : -d * (∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2 =
      -(d * ((∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2)) := by ring
  rw [e] at key
  exact key

end RicciFlow.Geometry.QuadraticDensity
