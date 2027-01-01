/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.WassersteinOne
import RicciFlow.MeasureTheory.WassersteinOne.Compact

/-!
# Exact Riemannian Dirac first moments
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Finite actual center distance is continuous. -/
theorem continuous_riemannianEDistOf_toReal (g : SmoothRiemannianMetric I M) (O : M) :
    Continuous (fun x => (riemannianEDistOf g O x).toReal) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  exact continuous_const.dist continuous_id
/-- Exact finite first-moment formula for transport from a Dirac probability. -/
theorem riemannianWassersteinOne_dirac_toReal_eq_integral
    (g : SmoothRiemannianMetric I M) (O : M) (μ : ProbabilityMeasure M) :
    (riemannianWassersteinOne g (Measure.dirac O).toProbabilityMeasure μ).toReal =
      ∫ x, (riemannianEDistOf g O x).toReal ∂(μ : Measure M) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  change (ProbabilityMeasure.wassersteinOne (Measure.dirac O).toProbabilityMeasure μ).toReal =
    ∫ x, dist O x ∂(μ : Measure M)
  rw [ProbabilityMeasure.wassersteinOne_dirac_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => dist_nonneg))]
end DifferentialGeometry
