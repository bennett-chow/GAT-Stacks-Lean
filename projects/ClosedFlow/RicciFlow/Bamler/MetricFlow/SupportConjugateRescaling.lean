/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportParabolicRescaling
import RicciFlow.Bamler.MetricFlow.SupportConjugateEquivalence

/-!
# Conjugate heat flows under support restriction and rescaling

The canonical support comparison for parabolic rescaling intertwines the actual
conjugate probabilities. Thus the two orders of these constructions agree as
conjugate heat flows, without a full-support or moment assumption on the input.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u

namespace Bamler.MetricFlow.ConjugateHeatFlow

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Lifting to intrinsic support and parabolically rescaling commute under the
canonical flow isometry, with the prescribed original probabilities. -/
theorem toIntrinsicSupport_parabolicRescale (μ : F.ConjugateHeatFlow)
    (c : ℝ≥0) [NeZero c] (t₀ : ℝ) :
    (F.supportFlowParabolicRescaleIsometry c t₀).mapConjugateHeatFlow
        (μ.toIntrinsicSupport.parabolicRescale F.supportFlow c t₀) =
      (μ.parabolicRescale F c t₀).toIntrinsicSupport := by
  apply ConjugateHeatFlow.ext
  intro t
  apply Subtype.ext
  apply ((F.parabolicRescale c t₀).supportFlow_measurableEmbedding t).map_injective
  refine Eq.trans ?_ ((μ.parabolicRescale F c t₀).toIntrinsicSupport_map_probability t).symm
  change (((μ.toIntrinsicSupport.probability (parabolicPreTime t)).toMeasure.map
      (F.supportFlow.parabolicRescaleEquiv c t₀ t)).map
        ((F.supportFlowParabolicRescaleIsometry c t₀).slice t)).map Subtype.val =
    (μ.probability (parabolicPreTime t)).toMeasure.map (F.parabolicRescaleEquiv c t₀ t)
  refine (Measure.map_map
    ((F.parabolicRescale c t₀).supportFlow_measurableEmbedding t).measurable
    ((F.supportFlowParabolicRescaleIsometry c t₀).slice t).continuous.measurable).trans ?_
  refine (Measure.map_map
    (((F.parabolicRescale c t₀).supportFlow_measurableEmbedding t).measurable.comp
      ((F.supportFlowParabolicRescaleIsometry c t₀).slice t).continuous.measurable)
    (F.supportFlow.parabolicRescaleEquiv c t₀ t).measurable).trans ?_
  change (μ.toIntrinsicSupport.probability (parabolicPreTime t)).toMeasure.map
      ((F.parabolicRescaleEquiv c t₀ t) ∘ Subtype.val) = _
  exact (Measure.map_map (F.parabolicRescaleEquiv c t₀ t).measurable
    (F.supportFlow_measurableEmbedding (parabolicPreTime t)).measurable).symm.trans
      (congrArg (fun η : Measure (F.Slice (parabolicPreTime t)) =>
        η.map (F.parabolicRescaleEquiv c t₀ t))
        (μ.toIntrinsicSupport_map_probability (parabolicPreTime t)))

end Bamler.MetricFlow.ConjugateHeatFlow
