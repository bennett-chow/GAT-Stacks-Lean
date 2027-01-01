/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
import RicciFlow.MeasureTheory.WassersteinOne.OptimalCoupling
import RicciFlow.MeasureTheory.Measure.CouplingPullback

/-!
# Realizing an ambient transport cost on the original product
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace Metric.CommonEmbedding
/-- An actual coupling on the original source product realizes the transport
cost of any common embedding, including infinite costs. -/
theorem exists_coupling_cost_eq
    {X Y : Type u} [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (e : CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ∃ q : Measure (X × Y), q.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
      (∫⁻ p, edist (e.left p.1) (e.right p.2) ∂q) = e.cost μ ν := by
  obtain ⟨r, hr, hcost⟩ := exists_isCoupling_lintegral_edist_eq
    (μ.map e.left) (ν.map e.right)
  obtain ⟨q, hq, hmap⟩ := exists_isCoupling_pullback μ ν
    e.isometry_left.isClosedEmbedding.measurableEmbedding
    e.isometry_right.isClosedEmbedding.measurableEmbedding hr
  refine ⟨q, hq, ?_⟩
  change (∫⁻ p, edist (e.left p.1) (e.right p.2) ∂q) =
    wassersteinOnePrimal (μ.map e.left) (ν.map e.right)
  rw [← hcost, ← hmap]
  exact (lintegral_map measurable_edist
    (e.isometry_left.continuous.measurable.prodMap e.isometry_right.continuous.measurable)).symm
end Metric.CommonEmbedding
