/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeMetricComparison
import RicciFlow.Geometry.Metric.ScalarVarianceComparison
import RicciFlow.Geometry.Hodge.ScalarVariance

/-! # Scalar variance control from a finite geometric gauge budget

The actual metric comparison is constructed from the current-metric gauge
increments. Only the finite accumulated budget is used; convergence of the
infinite iteration and curvature of its intermediate metrics are not inputs.
-/

noncomputable section
open Bundle Finset MeasureTheory Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Integral.Measure Geometry.Operator DifferentialForm Geometry.Hodge.Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A finite budget of actual geometric changes supplies the scalar second-
moment bound for Hodge coercivity. The mean term uses the actual current
volume, with no lower volume bound and no assumption on future gauges. -/
theorem SmoothRiemannianMetric.gaugeMetric_sequence_secondMoment_of_sum_le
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
    {n : ℕ} {η P : ℝ} (hbudget : ∑ i ∈ range n, δ i ≤ η)
    (hP : 0 ≤ P) (f : C^∞⟮I, M; ℝ⟯)
    (hgap : let μ := riemannianVolumeMeasure I M (g 0)
      (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) ≤
        P * ∫ x, normGradSqFun (g 0) f x ∂μ) :
    integralSmooth (g n) (f ^ 2) ≤
      (P * (Real.exp (4 * η)) ^ (Module.finrank ℝ E + 1)) *
        l2Pairing (g n) 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
          (exteriorDerivative (zeroFormLinearEquiv.symm f)) +
      ((riemannianVolumeMeasure I M (g n)).real univ)⁻¹ *
        (integralSmooth (g n) f) ^ 2 := by
  have hcmp := SmoothRiemannianMetric.gaugeMetric_sequence_comparison_of_sum_le
    g φ hφ hg δ hδ0 hδ hsmall hbudget
  apply integralSmooth_sq_le_of_scalar_variance
  exact Geometry.integral_norm_sub_average_sq_le_of_metric_comparison (g 0) (g n)
    (Real.exp_pos _) hP (fun x v => (hcmp x v).1) (fun x v => (hcmp x v).2)
    f.contMDiff hgap

end DifferentialGeometry
