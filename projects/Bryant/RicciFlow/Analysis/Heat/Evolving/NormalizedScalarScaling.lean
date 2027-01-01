/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelScalarScaling

/-! # Invariance of the scale-normalized scalar mean -/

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

/-- Multiplying the scalar mean by the squared radius restores exact
parabolic invariance, at every corresponding pair of times. -/
theorem normalized_integral_scalar_conjugate_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T s r : ℝ) (p : M) :
    (Real.sqrt c * r) ^ 2 *
      (∫ x, metricScalarAt (rescaledMetricFamily g c hc t₀ (c * (s - t₀))) x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t₀)
          (rescaledKernel (Module.finrank ℝ E) K c t₀) (c * (T - t₀)) p
          (c * (s - t₀))) =
      r ^ 2 * ∫ x, metricScalarAt (g s) x ∂conjugateKernelMeasure g K T p s := by
  rw [integral_scalar_conjugate_rescaled, mul_pow, Real.sq_sqrt hc.le]
  field_simp [hc.ne']

end RicciFlow.Analysis.Heat.Evolving
