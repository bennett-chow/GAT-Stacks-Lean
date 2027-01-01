/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.CostTriangle

/-!
# Gromov-Wasserstein distance through common ambient embeddings

Take the infimum of actual primal transport costs over complete separable
common ambient spaces in a fixed arbitrary universe. The extended pseudometric
laws are proved here. Identification of zero distance with support isometry
and passage to a space of isometry classes are separate obligations.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal

universe u

namespace MeasureTheory.ProbabilityMeasure
variable {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
/-- Infimum of transport costs over complete separable common ambient embeddings. -/
noncomputable def gromovWassersteinOne (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    ℝ≥0∞ := ⨅ e : Metric.CommonEmbedding X Y, e.cost μ ν
/-- Each common embedding supplies an upper bound for Gromov-Wasserstein distance. -/
theorem gromovWassersteinOne_le_cost (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (e : Metric.CommonEmbedding X Y) : gromovWassersteinOne μ ν ≤ e.cost μ ν :=
  iInf_le _ e
/-- Gromov-Wasserstein distance is symmetric. -/
theorem gromovWassersteinOne_comm (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    gromovWassersteinOne μ ν = gromovWassersteinOne ν μ := by
  apply le_antisymm
  · apply le_iInf
    intro e
    exact (gromovWassersteinOne_le_cost μ ν e.swap).trans_eq (e.cost_swap ν μ)
  · apply le_iInf
    intro e
    exact (gromovWassersteinOne_le_cost ν μ e.swap).trans_eq (e.cost_swap μ ν)
/-- The extended triangle inequality follows by gluing actual common embeddings. -/
theorem gromovWassersteinOne_triangle [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z) :
    gromovWassersteinOne μ ξ ≤ gromovWassersteinOne μ ν + gromovWassersteinOne ν ξ := by
  simp only [gromovWassersteinOne, ENNReal.iInf_add, ENNReal.add_iInf]
  apply le_iInf
  intro e
  apply le_iInf
  intro f
  obtain ⟨g, hg⟩ := Metric.CommonEmbedding.exists_cost_triangle f e μ ν ξ
  exact (iInf_le (fun g : Metric.CommonEmbedding X Z => g.cost μ ξ) g).trans hg
/-- The original space is an admissible common ambient space. -/
theorem gromovWassersteinOne_le_wassersteinOnePrimal
    [CompleteSpace X] [SeparableSpace X] [BorelSpace X] (μ ν : ProbabilityMeasure X) :
    gromovWassersteinOne μ ν ≤ wassersteinOnePrimal μ ν :=
  (gromovWassersteinOne_le_cost μ ν (Metric.CommonEmbedding.refl X)).trans_eq
    (Metric.CommonEmbedding.cost_refl μ ν)
/-- Every metric probability has zero distance from itself. -/
@[simp] theorem gromovWassersteinOne_self
    [CompleteSpace X] [SeparableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) :
    gromovWassersteinOne μ μ = 0 := by
  apply le_antisymm _ bot_le
  exact (gromovWassersteinOne_le_wassersteinOnePrimal μ μ).trans_eq
    (wassersteinOnePrimal_self μ)
/-- An isometric inclusion into the first source space bounds the changing-space
transport distance by the transport distance in that source. -/
theorem gromovWassersteinOne_le_wassersteinOnePrimal_map
    [CompleteSpace X] [SeparableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {f : Y → X} (hf : Isometry f) :
    gromovWassersteinOne μ ν ≤ wassersteinOnePrimal μ (ν.map f) := by
  let e : Metric.CommonEmbedding X Y :=
    ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      id, f, isometry_id, hf⟩
  have h := gromovWassersteinOne_le_cost μ ν e
  change gromovWassersteinOne μ ν ≤ wassersteinOnePrimal (μ.map id) (ν.map f) at h
  simpa only [ProbabilityMeasure.map_id] using h
end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.ProbabilityMeasure
/-- A strict upper bound for the infimum is realized by a common embedding. -/
theorem gromovWassersteinOne_lt_iff
    {X Y : Type u} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {r : ℝ≥0∞} :
    gromovWassersteinOne μ ν < r ↔
      ∃ e : Metric.CommonEmbedding X Y, e.cost μ ν < r := by
  simp only [gromovWassersteinOne, iInf_lt_iff]
end MeasureTheory.ProbabilityMeasure
