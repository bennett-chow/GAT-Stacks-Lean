/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.Basic
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient

/-!
# Reducing arbitrary common ambients to complete separable ones

The union of two complete isometric images is complete; the union of two
separable images is separable. Restricting to this union preserves transport
cost exactly. Thus the common-embedding infimum does not impose an additional
geometric condition on ambient spaces within the fixed universe.
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace
open scoped ENNReal

universe u

namespace Metric.CommonEmbedding
/-- Two complete separable source spaces embedded in any Borel metric ambient
have the same cost in a complete separable common ambient. -/
theorem exists_cost_eq_of_isometries
    {X Y Z : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    ∃ e : CommonEmbedding X Y, e.cost μ ν = wassersteinOnePrimal (μ.map i) (ν.map j) := by
  let S : Set Z := range i ∪ range j
  have hSc : IsComplete S :=
    hi.isUniformInducing.isComplete_range.union hj.isUniformInducing.isComplete_range
  have hSs : IsSeparable S := (isSeparable_range hi.continuous).union
    (isSeparable_range hj.continuous)
  let : CompleteSpace S := hSc.completeSpace_coe
  let : SeparableSpace S := hSs.separableSpace
  let f : X → S := fun x => ⟨i x, Or.inl (mem_range_self x)⟩
  let g : Y → S := fun y => ⟨j y, Or.inr (mem_range_self y)⟩
  have hf : Isometry f := by intro x y; exact hi x y
  have hg : Isometry g := by intro x y; exact hj x y
  let e : CommonEmbedding X Y :=
    ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f, g, hf, hg⟩
  refine ⟨e, ?_⟩
  have heq := wassersteinOnePrimal_map_eq_of_complete_source (μ.map f) (ν.map g)
    (f := fun z : S => (z : Z)) isometry_subtype_coe
  change wassersteinOnePrimal (μ.map f) (ν.map g) = _
  rw [← heq, ProbabilityMeasure.map_map μ measurable_subtype_coe hf.continuous.measurable,
    ProbabilityMeasure.map_map ν measurable_subtype_coe hg.continuous.measurable]
  rfl
end Metric.CommonEmbedding

namespace MeasureTheory.ProbabilityMeasure
/-- Any isometric embeddings into any Borel metric ambient space bound the
Gromov-Wasserstein infimum; the ambient need not be complete or separable. -/
theorem gromovWassersteinOne_le_of_isometries
    {X Y Z : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    gromovWassersteinOne μ ν ≤ wassersteinOnePrimal (μ.map i) (ν.map j) := by
  obtain ⟨e, he⟩ := Metric.CommonEmbedding.exists_cost_eq_of_isometries μ ν hi hj
  exact (gromovWassersteinOne_le_cost μ ν e).trans_eq he
end MeasureTheory.ProbabilityMeasure
