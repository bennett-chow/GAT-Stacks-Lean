/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeMetricComparison
import RicciFlow.Geometry.Metric.ScalarSobolevComparison

/-! # Scalar Sobolev control from a finite geometric gauge budget

The actual metric comparison is constructed from the current-metric gauge
increments. Only the finite accumulated budget is used; convergence of the
infinite iteration and curvature of its intermediate metrics are not inputs.
-/

noncomputable section
open Bundle Finset MeasureTheory Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite budget of actual geometric changes propagates the initial
normalized Sobolev estimate with a stage-independent explicit constant. -/
theorem SmoothRiemannianMetric.gaugeMetric_sequence_sobolev_of_sum_le
    (g : ℕ → SmoothRiemannianMetric I M)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v))
    {n : ℕ} {η S p : ℝ} (hbudget : ∑ i ∈ range n, δ i ≤ η)
    (hS : 0 ≤ S) (hp : 0 < p) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hsob : let μ := riemannianVolumeMeasure I M (g 0)
      let μ₁ := (μ univ)⁻¹ • μ
      (∫ x, ‖f x‖ ^ (2 * p) ∂μ₁) ^ p⁻¹ ≤
        S * ((∫ x, ‖f x‖ ^ 2 ∂μ₁) + ∫ x, normGradSqFun (g 0) f x ∂μ₁)) :
    let ν := riemannianVolumeMeasure I M (g n)
    let ν₁ := (ν univ)⁻¹ • ν
    let Q := Real.exp (4 * η)
    let c := Q ^ Module.finrank ℝ E
    (∫ x, ‖f x‖ ^ (2 * p) ∂ν₁) ^ p⁻¹ ≤
      (S * c ^ p⁻¹ * c * (1 + Q)) *
        ((∫ x, ‖f x‖ ^ 2 ∂ν₁) + ∫ x, normGradSqFun (g n) f x ∂ν₁) := by
  have hcmp := SmoothRiemannianMetric.gaugeMetric_sequence_comparison_of_sum_le
    g φ hφ hg δ hδ0 hδ hsmall hbudget
  exact Geometry.integral_norm_rpow_le_of_metric_comparison (g 0) (g n)
    (Real.exp_pos _) hS hp (fun x v => (hcmp x v).1) (fun x v => (hcmp x v).2) hf hsob

end DifferentialGeometry
