/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.Amalgamation
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric

/-!
# Common ambient embeddings for metric-measure transport

The witnesses contain actual isometries into a complete separable metric space.
Their existence and compatible gluing are proved using the metric amalgamation
construction. A single arbitrary universe is preserved by these constructions.
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace
open scoped ENNReal

universe u

namespace Metric
/-- Two isometric embeddings into a common complete separable metric space,
equipped with a Borel measurable structure. No transport bound is assumed. -/
structure CommonEmbedding (X Y : Type u) [MetricSpace X] [MetricSpace Y] where
  /-- The common ambient carrier, in the same universe as the source spaces. -/
  Space : Type u
  /-- The ambient metric. -/
  metric : MetricSpace Space
  /-- Metric completeness of the ambient space. -/
  complete : CompleteSpace Space
  /-- Separability of the ambient space. -/
  separable : SeparableSpace Space
  /-- The measurable structure used for pushforwards. -/
  measurableSpace : MeasurableSpace Space
  /-- The measurable structure is the Borel sigma algebra. -/
  borelSpace : BorelSpace Space
  /-- The first source embedding. -/
  left : X → Space
  /-- The second source embedding. -/
  right : Y → Space
  /-- The first map preserves distances. -/
  isometry_left : Isometry left
  /-- The second map preserves distances. -/
  isometry_right : Isometry right
attribute [instance] CommonEmbedding.metric CommonEmbedding.complete
  CommonEmbedding.separable CommonEmbedding.measurableSpace CommonEmbedding.borelSpace
namespace CommonEmbedding
variable {X Y Z : Type u} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
/-- Interchange the two source embeddings. -/
def swap (e : CommonEmbedding X Y) : CommonEmbedding Y X :=
  ⟨e.Space, e.metric, e.complete, e.separable, e.measurableSpace, e.borelSpace,
    e.right, e.left, e.isometry_right, e.isometry_left⟩
/-- Use a complete separable source itself as the common ambient space. -/
def refl (X : Type u) [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] : CommonEmbedding X X :=
  ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    id, id, isometry_id, isometry_id⟩
/-- Every pair of separable metric spaces has a complete separable common ambient space. -/
theorem nonempty [SeparableSpace X] [SeparableSpace Y] :
    Nonempty (CommonEmbedding X Y) := by
  let f : Empty → X := Empty.elim
  let g : Empty → Y := Empty.elim
  have hf : Isometry f := by intro x; exact Empty.elim x
  have hg : Isometry g := by intro x; exact Empty.elim x
  obtain ⟨Z, mZ, cZ, sZ, i, j, hi, hj, _⟩ :=
    Metric.exists_complete_separable_amalgam hf hg
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  exact ⟨⟨Z, mZ, cZ, sZ, inferInstance, inferInstance, i, j, hi, hj⟩⟩
/-- Two common embeddings with a shared middle space can be glued, with all
three source maps and the two ambient maps explicitly compatible. -/
theorem exists_amalgam (e : CommonEmbedding X Y) (f : CommonEmbedding Y Z) :
    ∃ (g : CommonEmbedding X Z) (i : e.Space → g.Space) (j : f.Space → g.Space),
      Isometry i ∧ Isometry j ∧ g.left = i ∘ e.left ∧ g.right = j ∘ f.right ∧
      i ∘ e.right = j ∘ f.left := by
  obtain ⟨W, mW, cW, sW, i, j, hi, hj, hcomm⟩ :=
    Metric.exists_complete_separable_amalgam e.isometry_right f.isometry_left
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  refine ⟨⟨W, mW, cW, sW, inferInstance, inferInstance, i ∘ e.left, j ∘ f.right,
    hi.comp e.isometry_left, hj.comp f.isometry_right⟩, i, j, hi, hj, rfl, rfl, hcomm⟩
/-- The primal transport cost of the two pushforward probabilities. -/
noncomputable def cost [MeasurableSpace X] [MeasurableSpace Y]
    (e : CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : ℝ≥0∞ :=
  wassersteinOnePrimal (μ.map e.left) (ν.map e.right)
/-- Interchanging the embeddings does not change their transport cost. -/
theorem cost_swap [MeasurableSpace X] [MeasurableSpace Y]
    (e : CommonEmbedding X Y) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    e.swap.cost ν μ = e.cost μ ν := by
  exact wassersteinOnePrimal_comm (ν.map e.right) (μ.map e.left)
/-- The identity common embedding gives the original primal transport distance. -/
theorem cost_refl [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : ProbabilityMeasure X) : (refl X).cost μ ν = wassersteinOnePrimal μ ν := by
  change wassersteinOnePrimal (μ.map id) (ν.map id) = _
  have hmap (ρ : ProbabilityMeasure X) : ρ.map id = ρ := by
    exact ProbabilityMeasure.map_id ρ
  rw [hmap, hmap]
end CommonEmbedding
end Metric
