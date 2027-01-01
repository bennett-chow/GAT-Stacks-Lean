/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.RicciSoliton.SpatialWeightConsumer
import RicciFlow.Geometry.Metric.RicciSoliton.GaussianLoss

/-! # The vanishing alternative for a spatial weight

In `gaussian_limits_of_spatial_weight` the normalized Gaussian integral `Z_W(T)/T` of the weight
tends to some `L ≥ 0`. If the weight is integrable against `1/(1+f)`, then
`gaussian_loss_sublinear` applied to `W` gives `Z_W(T)/T → 0`, so `L = 0`, and the scalar and
volume quantities are sublinear as well.

* `gaussian_limits_zero_of_spatial_weight`: under the hypotheses of
  `gaussian_limits_of_spatial_weight` and `W/(1+f) ∈ L¹`, the three normalized quantities tend
  to `0`.

A positive limit therefore requires `W/(1+f) ∉ L¹`.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Vanishing alternative. Under the hypotheses of `gaussian_limits_of_spatial_weight`, if in
addition `W/(1+f)` is integrable, then `p/(1+f)` is integrable and `Z_W/T`, `R/T` and `Z/T` all
tend to `0`. -/
theorem gaussian_limits_zero_of_spatial_weight [SFinite μ] {Z R D G Q : ℝ → ℝ}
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
    (hd : ∀ᶠ t in atTop, HasDerivAt Z ((2 * Z t - (1 - t⁻¹) * R t) / t) t)
    (hWi : Integrable (fun x => W x / (1 + f x)) μ) :
    Integrable (fun x => p x / (1 + f x)) μ ∧
      Tendsto (fun t => (∫ x, W x * Real.exp (-(f x / t)) ∂μ) / t) atTop (𝓝 0) ∧
      Tendsto (fun t => R t / t) atTop (𝓝 0) ∧
      Tendsto (fun t => Z t / t) atTop (𝓝 0) := by
  obtain ⟨hpi, L, -, hF, hR, hZ⟩ := gaussian_limits_of_spatial_weight hp hf hp0 hf0 hC hd0 hE
    hW hS hE0 hW0 hSW0 hEi hSWi hY hslice hb hd
  have h0 := (gaussian_loss_sublinear μ f W hf.aemeasurable (Eventually.of_forall hf0) hWi).2
  have hL : L = 0 := tendsto_nhds_unique hF h0
  subst hL
  simp only [mul_zero] at hR hZ
  exact ⟨hpi, h0, hR, hZ⟩

end RicciFlow.Geometry.QuadraticDensity
