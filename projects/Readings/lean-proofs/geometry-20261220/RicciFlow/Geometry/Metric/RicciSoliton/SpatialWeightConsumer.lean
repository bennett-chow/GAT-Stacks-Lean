/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.RicciSoliton.ExpandedIdentityConsumer

/-! # The combined application with a spatial weight

On the volume dichotomy page the quantity in (3.4) is `F = Z_W`, the Gaussian integral of a
spatial weight `W`, and the Gaussian pairing contains the single integral
`∫ ((2S - 1)/T - S/T²) W e^{-f/T} dμ` with scalar curvature `S`. This file expands that integral
and specializes `gaussian_limits_of_expanded_identity` to `F = Z_W`, `H = S W`.

* `RicciFlow.Analysis.integral_scale_pairing`: for any measure, if `W B` and `S W B` are
  integrable, then `∫ ((2S - 1)/T - S/T²) W B = (2 Z_{SW} - Z_W)/T - Z_{SW}/T²`.
* `gaussian_limits_of_spatial_weight`: the combined application with `F = Z_W`, `H = S W`.
  Nonnegativity of `F` follows from `W ≥ 0`.

The pairing bound (3.2), the identity (3.4) itself (differentiation under the integral), the
slice hypotheses, the geometric estimates and the trace identity are inputs.
-/

namespace RicciFlow.Analysis

open MeasureTheory

/-- Linearity of the Gaussian pairing in (3.4): if `W B` and `S W B` are integrable, then
`∫ ((2S - 1)/T - S/T²) W B dμ = (2 ∫ S W B - ∫ W B)/T - (∫ S W B)/T²`. -/
theorem integral_scale_pairing {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S W B : X → ℝ} (T : ℝ) (hW : Integrable (fun x => W x * B x) μ)
    (hSW : Integrable (fun x => S x * W x * B x) μ) :
    ∫ x, ((2 * S x - 1) / T - S x / T ^ 2) * W x * B x ∂μ =
      (2 * ∫ x, S x * W x * B x ∂μ - ∫ x, W x * B x ∂μ) / T -
        (∫ x, S x * W x * B x ∂μ) / T ^ 2 := by
  have e : (fun x => ((2 * S x - 1) / T - S x / T ^ 2) * W x * B x) =
      fun x => ((2 / T) * (S x * W x * B x) - (1 / T) * (W x * B x)) -
        (1 / T ^ 2) * (S x * W x * B x) := by
    funext x; ring
  have h1 : Integrable (fun x => (2 / T) * (S x * W x * B x) - (1 / T) * (W x * B x)) μ :=
    (hSW.const_mul _).sub (hW.const_mul _)
  rw [e, integral_sub h1 (hSW.const_mul _),
    integral_sub (hSW.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  ring

end RicciFlow.Analysis

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Combined application with a spatial weight. Write `Z_u(T) = ∫ u e^{-f/T} dμ`. Suppose that,
for all large `T`, `Z_W(t)/t` has derivative `G(T)` at `T`, the slices `W e^{-f/T}` and
`S W e^{-f/T}` are integrable, `Q(T) ≤ -d Z_p(T) + Z_E(T)` (`d > 0`), and
`(1 - 1/T) T² G(T) = Q(T) + ∫ ((2S - 1)/T - S/T²) W e^{-f/T} dμ`. Assume `W ≥ 0`, `S W ≥ 0`,
`E ≥ 0` are measurable with `E/(1+f)` and `S W/(1+f)²` integrable, that the slices of `p` are
integrable at arbitrarily large scales, and that the bounds and trace identity of
`fixed_weight_gaussian` hold with `F = Z_W` and loss `Z_p`. Then `p/(1+f)` is integrable and, for
one `L ≥ 0`, `Z_W/T → L`, `R/T → 2L` and `Z/T → 2L`. -/
theorem gaussian_limits_of_spatial_weight [SFinite μ] {Z R D G Q : ℝ → ℝ}
    {p f E W S : X → ℝ} {C d : ℝ} (hp : Measurable p) (hf : Measurable f)
    (hp0 : ∀ x, 0 ≤ p x) (hf0 : ∀ x, 0 ≤ f x) (hC : 0 < C) (hd0 : 0 < d)
    (hE : Measurable E) (hW : Measurable W) (hS : Measurable S) (hE0 : ∀ x, 0 ≤ E x)
    (hW0 : ∀ x, 0 ≤ W x) (hSW0 : ∀ x, 0 ≤ S x * W x)
    (hEi : Integrable (fun x => E x / (1 + f x)) μ)
    (hSWi : Integrable (fun x => S x * W x / (1 + f x) ^ 2) μ)
    (hY : ∀ᶠ T in atTop,
      HasDerivAt (fun t => (∫ x, W x * Real.exp (-(f x / t)) ∂μ) / t) (G T) T ∧
      Integrable (fun x => W x * Real.exp (-(f x / T))) μ ∧
      Integrable (fun x => S x * W x * Real.exp (-(f x / T))) μ ∧
      Q T ≤ -(d * ∫ x, p x * Real.exp (-(f x / T)) ∂μ) +
        ∫ x, E x * Real.exp (-(f x / T)) ∂μ ∧
      (1 - 1 / T) * T ^ 2 * G T = Q T +
        ∫ x, ((2 * S x - 1) / T - S x / T ^ 2) * W x * Real.exp (-(f x / T)) ∂μ)
    (hslice : ∃ᶠ T in atTop, Integrable (fun x => p x * Real.exp (-(f x / T))) μ)
    (hb : ∀ᶠ t in atTop, 0 ≤ Z t ∧
      Z t ≤ C * ((∫ x, W x * Real.exp (-(f x / t)) ∂μ) +
        ∫ x, p x * Real.exp (-(f x / t)) ∂μ) ∧
      D t ^ 2 ≤ Z t * ∫ x, p x * Real.exp (-(f x / t)) ∂μ ∧
      |R t / 2 - (∫ x, W x * Real.exp (-(f x / t)) ∂μ) - D t| ≤
        C * ∫ x, p x * Real.exp (-(f x / t)) ∂μ)
    (hd : ∀ᶠ t in atTop, HasDerivAt Z ((2 * Z t - (1 - t⁻¹) * R t) / t) t) :
    Integrable (fun x => p x / (1 + f x)) μ ∧ ∃ L, 0 ≤ L ∧
      Tendsto (fun t => (∫ x, W x * Real.exp (-(f x / t)) ∂μ) / t) atTop (𝓝 L) ∧
      Tendsto (fun t => R t / t) atTop (𝓝 (2 * L)) ∧
      Tendsto (fun t => Z t / t) atTop (𝓝 (2 * L)) := by
  refine gaussian_limits_of_expanded_identity (G := G) (Q := Q)
    (F := fun t => ∫ x, W x * Real.exp (-(f x / t)) ∂μ) (H := fun x => S x * W x)
    hp hf hp0 hf0 hC hd0 hE (hS.mul hW) hE0 hSW0 hEi hSWi ?_ hslice hb hd
  filter_upwards [hY] with T ⟨h1, hWi, hSWi', hQ, hG⟩
  refine ⟨h1, hQ, ?_, integral_nonneg fun x => mul_nonneg (hW0 x) (Real.exp_pos _).le⟩
  have key := RicciFlow.Analysis.integral_scale_pairing (S := S) (W := W)
    (B := fun x => Real.exp (-(f x / T))) T hWi hSWi'
  beta_reduce at key ⊢
  rw [hG, key]
  ring

end RicciFlow.Geometry.QuadraticDensity
