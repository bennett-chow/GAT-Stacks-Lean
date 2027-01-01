/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
import RicciFlow.MeasureTheory.WassersteinOne.Isometry

/-!
# Gluing common embeddings and controlling transport cost
-/

open MeasureTheory ProbabilityMeasure
open scoped ENNReal

universe u

namespace Metric.CommonEmbedding
/-- One amalgam, chosen before all probabilities, bounds every transport cost
by the sum of the two original costs. -/
theorem exists_forall_cost_triangle {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    (e : CommonEmbedding X Y) (f : CommonEmbedding Y Z) :
    ∃ g : CommonEmbedding X Z,
      ∀ (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z),
        g.cost μ ξ ≤ e.cost μ ν + f.cost ν ξ := by
  obtain ⟨g, i, j, hi, hj, hl, hr, hcomm⟩ := exists_amalgam e f
  refine ⟨g, ?_⟩
  intro μ ν ξ
  have hi' := hi.continuous.measurable
  have hj' := hj.continuous.measurable
  have hl' : μ.map g.left = (μ.map e.left).map i := by
    rw [ProbabilityMeasure.map_map μ hi' e.isometry_left.continuous.measurable, hl]
  have hr' : ξ.map g.right = (ξ.map f.right).map j := by
    rw [ProbabilityMeasure.map_map ξ hj' f.isometry_right.continuous.measurable, hr]
  have hm : (ν.map e.right).map i = (ν.map f.left).map j := by
    rw [ProbabilityMeasure.map_map ν hi' e.isometry_right.continuous.measurable,
      ProbabilityMeasure.map_map ν hj' f.isometry_left.continuous.measurable, hcomm]
  change wassersteinOnePrimal (μ.map g.left) (ξ.map g.right) ≤ _
  rw [hl', hr']
  calc
    _ ≤ wassersteinOnePrimal ((μ.map e.left).map i) ((ν.map e.right).map i) +
        wassersteinOnePrimal ((ν.map e.right).map i) ((ξ.map f.right).map j) :=
      wassersteinOnePrimal_triangle _ _ _
    _ = e.cost μ ν + f.cost ν ξ := by
      rw [wassersteinOnePrimal_map_eq (μ.map e.left) (ν.map e.right) hi, hm,
        wassersteinOnePrimal_map_eq (ν.map f.left) (ξ.map f.right) hj]
      rfl
/-- Gluing common embeddings gives an actual third common embedding whose
transport cost is at most the sum of the two original costs. -/
theorem exists_cost_triangle {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    (e : CommonEmbedding X Y) (f : CommonEmbedding Y Z)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z) :
    ∃ g : CommonEmbedding X Z, g.cost μ ξ ≤ e.cost μ ν + f.cost ν ξ := by
  obtain ⟨g, hg⟩ := exists_forall_cost_triangle e f
  exact ⟨g, hg μ ν ξ⟩
end Metric.CommonEmbedding
