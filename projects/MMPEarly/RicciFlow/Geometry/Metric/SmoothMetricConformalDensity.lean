/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.PositiveSmoothFunctions
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Conformal

/-!
# The actual density of a conformal metric

The ratio is the measure of the conformal metric relative to the original
metric. It is exp(n u), retaining the pinned metric convention exp(2u).
-/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The existing density of a conformal metric is the actual exp(n u), in the stated direction. -/
theorem riemannianVolumeDensity_conformalMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    riemannianVolumeDensity g (conformalMetric g u) x =
      Real.exp ((Module.finrank ℝ E : ℝ) * u x) := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source g (conformalMetric g u) x
    (mem_chart_source E x), chartDensity_conformalMetric]
  exact mul_div_cancel_right₀ _ (ne_of_gt (chartDensity_pos g x (mem_chart_source E x)))

/-- The bundled density is literally the positive exponential in the existing smooth carrier. -/
theorem riemannianVolumeDensitySmoothMap_conformalMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    riemannianVolumeDensitySmoothMap g (conformalMetric g u) =
      (PositiveSmoothFunctions.exp ((Module.finrank ℝ E : ℝ) • u)).val := by
  ext x
  exact riemannianVolumeDensity_conformalMetric g u x

end DifferentialGeometry.Integral.Measure
