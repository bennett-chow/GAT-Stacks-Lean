/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVarianceLocalization
import RicciFlow.Geometry.Metric.WassersteinOne
import RicciFlow.Geometry.Metric.Variance

/-!
# Actual Riemannian first moments from localized positive weight
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff

namespace DifferentialGeometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Positive localized mass controls actual Riemannian transport to its center. -/
theorem riemannianWassersteinOne_dirac_le_of_localized_weight
    (g : SmoothRiemannianMetric I M) (μ : ProbabilityMeasure M) (O : M)
    (f : M → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {R c : ℝ} (hc : 0 < c) (hmass : c ≤ ∫ x, f x ∂(μ : Measure M))
    (hsupport : ∀ x, f x ≠ 0 → (riemannianEDistOf g O x).toReal ≤ R) :
    (riemannianWassersteinOne g μ (Measure.dirac O).toProbabilityMeasure).toReal ≤
      R + Real.sqrt ((riemannianMetricVariance g (μ : Measure M) (μ : Measure M)).toReal / c) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := integral_dist_le_of_localized_weight μ O f hf hf0 hf1 hc hmass hsupport
  rw [riemannianMetricVariance_toReal_eq_integral_prod_sq]
  change (ProbabilityMeasure.wassersteinOne μ (Measure.dirac O).toProbabilityMeasure).toReal ≤ _
  rw [ProbabilityMeasure.wassersteinOne_comm,
    ProbabilityMeasure.wassersteinOne_dirac_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => dist_nonneg))]
  exact h
end DifferentialGeometry
