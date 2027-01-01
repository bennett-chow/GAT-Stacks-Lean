/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
/-! # Transport symmetry and triangle in arbitrary metric ambients
A finite union of complete separable source images supplies the space on which
the metric laws are applied. No completeness or separability of the ambient,
finite moment, or equality of carrier universes is required.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure
private theorem map_subtype_cost
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] {S : Set Z}
    [CompleteSpace S] [SeparableSpace S]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {f : X → S} {g : Y → S} (hf : Measurable f) (hg : Measurable g) :
    wassersteinOnePrimal (μ.map (fun x => (f x : Z))) (ν.map (fun y => (g y : Z))) =
      wassersteinOnePrimal (μ.map f) (ν.map g) := by
  have h := wassersteinOnePrimal_map_eq_of_complete_source (μ.map f) (ν.map g)
    (f := fun z : S => (z : Z)) isometry_subtype_coe
  rw [ProbabilityMeasure.map_map μ measurable_subtype_coe hf,
    ProbabilityMeasure.map_map ν measurable_subtype_coe hg] at h
  exact h

/-- Embedded primal transport is symmetric in any Borel metric ambient. -/
theorem wassersteinOnePrimal_map_comm
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    wassersteinOnePrimal (μ.map i) (ν.map j) =
      wassersteinOnePrimal (ν.map j) (μ.map i) := by
  let S : Set Z := range i ∪ range j
  have hSc : IsComplete S :=
    hi.isUniformInducing.isComplete_range.union hj.isUniformInducing.isComplete_range
  have hSs : IsSeparable S := (isSeparable_range hi.continuous).union
    (isSeparable_range hj.continuous)
  let : CompleteSpace S := hSc.completeSpace_coe
  let : SeparableSpace S := hSs.separableSpace
  let f : X → S := fun x => ⟨i x, Or.inl (mem_range_self x)⟩
  let g : Y → S := fun y => ⟨j y, Or.inr (mem_range_self y)⟩
  have hf : Isometry f := fun x y => hi x y
  have hg : Isometry g := fun x y => hj x y
  exact (map_subtype_cost μ ν hf.continuous.measurable hg.continuous.measurable).trans
    ((wassersteinOnePrimal_comm (μ.map f) (ν.map g)).trans
      (map_subtype_cost ν μ hg.continuous.measurable hf.continuous.measurable).symm)

/-- Embedded primal transport satisfies the extended triangle inequality in any
Borel metric ambient, for three complete separable sources in arbitrary universes. -/
theorem wassersteinOnePrimal_map_triangle
    {X Y Z W : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MetricSpace Z] [CompleteSpace Z] [SeparableSpace Z] [MetricSpace W]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace W] [BorelSpace W]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (ξ : ProbabilityMeasure Z)
    {i : X → W} {j : Y → W} {k : Z → W}
    (hi : Isometry i) (hj : Isometry j) (hk : Isometry k) :
    wassersteinOnePrimal (μ.map i) (ξ.map k) ≤
      wassersteinOnePrimal (μ.map i) (ν.map j) +
        wassersteinOnePrimal (ν.map j) (ξ.map k) := by
  let S : Set W := (range i ∪ range j) ∪ range k
  have hSc : IsComplete S :=
    (hi.isUniformInducing.isComplete_range.union hj.isUniformInducing.isComplete_range).union
      hk.isUniformInducing.isComplete_range
  have hSs : IsSeparable S := ((isSeparable_range hi.continuous).union
    (isSeparable_range hj.continuous)).union (isSeparable_range hk.continuous)
  let : CompleteSpace S := hSc.completeSpace_coe
  let : SeparableSpace S := hSs.separableSpace
  let f : X → S := fun x => ⟨i x, Or.inl (Or.inl (mem_range_self x))⟩
  let g : Y → S := fun y => ⟨j y, Or.inl (Or.inr (mem_range_self y))⟩
  let h : Z → S := fun z => ⟨k z, Or.inr (mem_range_self z)⟩
  have hf : Isometry f := fun x y => hi x y
  have hg : Isometry g := fun x y => hj x y
  have hh : Isometry h := fun x y => hk x y
  calc
    _ = wassersteinOnePrimal (μ.map f) (ξ.map h) :=
      map_subtype_cost μ ξ hf.continuous.measurable hh.continuous.measurable
    _ ≤ wassersteinOnePrimal (μ.map f) (ν.map g) +
        wassersteinOnePrimal (ν.map g) (ξ.map h) := wassersteinOnePrimal_triangle _ _ _
    _ = _ := congrArg₂ (· + ·)
      (map_subtype_cost μ ν hf.continuous.measurable hg.continuous.measurable).symm
      (map_subtype_cost ν ξ hg.continuous.measurable hh.continuous.measurable).symm
end MeasureTheory.ProbabilityMeasure
