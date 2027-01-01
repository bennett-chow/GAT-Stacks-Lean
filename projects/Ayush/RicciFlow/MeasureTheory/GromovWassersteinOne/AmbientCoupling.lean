/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientReduction
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
/-! # A common ambient and transport bounds from an actual coupling -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace Metric.CommonEmbedding
/-- The union of two complete separable isometric images supplies a complete separable ambient
with the original cross-distances. -/
noncomputable def ofIsometries
    {X Y Z : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    Metric.CommonEmbedding X Y := by
  let S : Set Z := range i ∪ range j
  have hSc : IsComplete S :=
    hi.isUniformInducing.isComplete_range.union hj.isUniformInducing.isComplete_range
  have hSs : IsSeparable S := (isSeparable_range hi.continuous).union
    (isSeparable_range hj.continuous)
  let : CompleteSpace S := hSc.completeSpace_coe
  let : SeparableSpace S := hSs.separableSpace
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let f : X → S := fun x => ⟨i x, Or.inl (mem_range_self x)⟩
  let g : Y → S := fun y => ⟨j y, Or.inr (mem_range_self y)⟩
  have hf : Isometry f := by intro x y; exact hi x y
  have hg : Isometry g := by intro x y; exact hj x y
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f, g, hf, hg⟩

/-- The reduced common ambient preserves cross-distances. -/
theorem ofIsometries_dist
    {X Y Z : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) (x : X) (y : Y) :
    dist ((ofIsometries hi hj).left x) ((ofIsometries hi hj).right y) = dist (i x) (j y) := rfl

/-- The reduced common ambient preserves extended cross-distances. -/
theorem ofIsometries_edist
    {X Y Z : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) (x : X) (y : Y) :
    edist ((ofIsometries hi hj).left x) ((ofIsometries hi hj).right y) = edist (i x) (j y) := rfl
end Metric.CommonEmbedding

namespace MeasureTheory.ProbabilityMeasure
/-- Pushing an actual coupling into an isometric ambient bounds transport by its cross-cost.
No separability hypothesis on the given ambient is needed. -/
theorem wassersteinOnePrimal_map_le_coupling_cost
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {q : Measure (X × Y)} (hq : q.IsCoupling (μ : Measure X) ν)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    wassersteinOnePrimal (μ.map i) (ν.map j) ≤
      ∫⁻ p, edist (i p.1) (j p.2) ∂q := by
  calc
    _ ≤ ∫⁻ p, edist p.1 p.2 ∂q.map (Prod.map i j) :=
      wassersteinOnePrimal_le_cost (μ.map i) (ν.map j)
        (hq.map hi.continuous.measurable hj.continuous.measurable)
    _ = _ := (hi.isClosedEmbedding.measurableEmbedding.prodMap
      hj.isClosedEmbedding.measurableEmbedding).lintegral_map (fun p => edist p.1 p.2)

/-- An actual coupling in any metric ambient bounds Gromov--Wasserstein distance. -/
theorem gromovWassersteinOne_le_coupling_cost
    {X Y Z : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {q : Measure (X × Y)} (hq : q.IsCoupling (μ : Measure X) ν)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    gromovWassersteinOne μ ν ≤ ∫⁻ p, edist (i p.1) (j p.2) ∂q :=
  (gromovWassersteinOne_le_of_isometries μ ν hi hj).trans
    (wassersteinOnePrimal_map_le_coupling_cost μ ν hq hi hj)
end MeasureTheory.ProbabilityMeasure
