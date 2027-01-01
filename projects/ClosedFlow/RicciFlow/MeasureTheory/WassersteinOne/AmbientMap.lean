/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
/-! # Changing the ambient space by an isometric embedding
Only the probability-bearing source spaces must be complete and separable.
Both ambient spaces can be arbitrary Borel metric spaces in independent universes.
-/
open MeasureTheory Set TopologicalSpace
namespace MeasureTheory.ProbabilityMeasure

/-- Postcomposing both actual source embeddings by an ambient isometry preserves
their exact primal transport cost, including infinite values. -/
theorem wassersteinOnePrimal_map_comp_isometry
    {X Y Z W : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y]
    [MetricSpace Z] [MetricSpace W]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace W] [BorelSpace W]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} {k : Z → W}
    (hi : Isometry i) (hj : Isometry j) (hk : Isometry k) :
    wassersteinOnePrimal (μ.map (k ∘ i)) (ν.map (k ∘ j)) =
      wassersteinOnePrimal (μ.map i) (ν.map j) := by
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
  have h₁ := wassersteinOnePrimal_map_eq_of_complete_source (μ.map f) (ν.map g)
    isometry_subtype_coe
  have h₂ := wassersteinOnePrimal_map_eq_of_complete_source (μ.map f) (ν.map g)
    (hk.comp isometry_subtype_coe)
  rw [ProbabilityMeasure.map_map μ measurable_subtype_coe hf.continuous.measurable,
    ProbabilityMeasure.map_map ν measurable_subtype_coe hg.continuous.measurable] at h₁
  rw [ProbabilityMeasure.map_map μ (hk.comp isometry_subtype_coe).continuous.measurable
      hf.continuous.measurable,
    ProbabilityMeasure.map_map ν (hk.comp isometry_subtype_coe).continuous.measurable
      hg.continuous.measurable] at h₂
  exact h₂.trans h₁.symm
end MeasureTheory.ProbabilityMeasure
