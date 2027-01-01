/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WassersteinOne
import RicciFlow.MeasureTheory.WassersteinOne.MetricComparison
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

/-! # Scaling the actual Riemannian Wasserstein distance -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive constant scaling of the actual metric multiplies its dual
Wasserstein distance by the square root of that constant. The same two
probability measures are used; no kernel or moment bound is required. -/
theorem riemannianWassersteinOne_scaleMetric
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (μ ν : ProbabilityMeasure M) :
    riemannianWassersteinOne (scaleMetric c hc g) μ ν =
      ENNReal.ofReal (Real.sqrt c) * riemannianWassersteinOne g μ ν := by
  let C : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
  have hC : (C : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt c) := by
    exact ENNReal.ofReal_coe_nnreal.symm
  have hd (x y : M) : (scaleMetric c hc g).toPseudoMetricSpace.dist x y =
      (C : ℝ) * g.toPseudoMetricSpace.dist x y := by
    change (riemannianEDistOf (scaleMetric c hc g) x y).toReal =
      Real.sqrt c * (riemannianEDistOf g x y).toReal
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]
  simpa only [riemannianWassersteinOne, hC] using
    ProbabilityMeasure.wassersteinOne_eq_mul_of_dist_eq g.toPseudoMetricSpace
      (scaleMetric c hc g).toPseudoMetricSpace μ ν C hd

end DifferentialGeometry
