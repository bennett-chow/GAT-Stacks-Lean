/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.MeasureTheory.WassersteinOne.Compact

/-!
# Canonical dual Wasserstein one with an explicit Riemannian metric

The metric argument is retained at each time slice; no surrogate cost is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry

namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Canonical bounded-test dual Wasserstein distance for an explicit actual metric. -/
def riemannianWassersteinOne (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) : ℝ≥0∞ :=
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  ProbabilityMeasure.wassersteinOne μ ν

/-- Compactness makes the actual dual Wasserstein distance finite. -/
theorem riemannianWassersteinOne_ne_top (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) : riemannianWassersteinOne g μ ν ≠ ⊤ := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinOne_ne_top μ ν

/-- The distance between Dirac probabilities is the actual Riemannian distance. -/
theorem riemannianWassersteinOne_dirac_dirac (g : SmoothRiemannianMetric I M) (x y : M) :
    riemannianWassersteinOne g (Measure.dirac x).toProbabilityMeasure
      (Measure.dirac y).toProbabilityMeasure = riemannianEDistOf g x y := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact ProbabilityMeasure.wassersteinOne_dirac_dirac x y

/-- Actual-metric dual testing on the compact manifold, without a free surrogate distance. -/
theorem riemannianWassersteinOne_le_iff_lipschitz (g : SmoothRiemannianMetric I M)
    (μ ν : ProbabilityMeasure M) (r : ℝ≥0∞) :
    riemannianWassersteinOne g μ ν ≤ r ↔ ∀ f : M → ℝ,
      (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) →
      ENNReal.ofReal ((∫ x, f x ∂(μ : Measure M)) - ∫ x, f x ∂(ν : Measure M)) ≤ r := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have he (f : M → ℝ) : LipschitzWith 1 f ↔
      ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y := by
    simp only [LipschitzWith,ENNReal.coe_one,one_mul]
    rfl
  change ProbabilityMeasure.wassersteinOne μ ν ≤ r ↔ _
  rw [ProbabilityMeasure.wassersteinOne_le_iff_lipschitz]
  simp only [he]
end DifferentialGeometry
