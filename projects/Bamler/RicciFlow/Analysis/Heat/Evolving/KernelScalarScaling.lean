/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # Exact scaling of scalar curvature averaged against the actual kernel -/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The unnormalized scalar mean acquires the inverse metric factor.
In particular, an upper bound with a fixed tolerance is not itself a
scale-invariant expression. No kernel equation or time ordering is needed. -/
theorem integral_scalar_conjugate_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T s : ℝ) (p : M) :
    (∫ x, metricScalarAt (rescaledMetricFamily g c hc t₀ (c * (s - t₀))) x
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) (c * (T - t₀)) p
        (c * (s - t₀))) =
      c⁻¹ * ∫ x, metricScalarAt (g s) x ∂conjugateKernelMeasure g K T p s := by
  rw [conjugateKernelMeasure_rescaled]
  have ht : t₀ + c * (s - t₀) / c = s := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  simp only [rescaledMetricFamily, ht, metricScalarAt_scaleMetric, integral_const_mul]

end RicciFlow.Analysis.Heat.Evolving
