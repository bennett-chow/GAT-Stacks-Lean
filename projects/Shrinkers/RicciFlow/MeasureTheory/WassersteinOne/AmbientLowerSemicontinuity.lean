/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.LowerSemicontinuity
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
/-! # Lower semicontinuity of transport in arbitrary metric ambients
Only the complete separable source slices are needed. The ambient need not be
separable or complete. Restriction to the union of the two isometric images
identifies every transport cost with one on a complete separable space.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- Transport between probabilities on two fixed complete separable sources,
after fixed isometric embeddings into any Borel metric space, is jointly lower
semicontinuous for weak convergence. Costs may be infinite and no moment bound
is required. The three carrier universes may differ. -/
theorem lowerSemicontinuous_wassersteinOnePrimal_map_of_isometries
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    LowerSemicontinuous (fun p : ProbabilityMeasure X × ProbabilityMeasure Y =>
      wassersteinOnePrimal (p.1.map i) (p.2.map j)) := by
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
  have hc : Continuous (fun p : ProbabilityMeasure X × ProbabilityMeasure Y =>
      (p.1.map f, p.2.map g)) :=
    ((ProbabilityMeasure.continuous_map hf.continuous).comp continuous_fst).prodMk
      ((ProbabilityMeasure.continuous_map hg.continuous).comp continuous_snd)
  have heq (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
      wassersteinOnePrimal (μ.map f) (ν.map g) =
        wassersteinOnePrimal (μ.map i) (ν.map j) := by
    have hh := wassersteinOnePrimal_map_eq_of_complete_source (μ.map f) (ν.map g)
      (f := fun z : S => (z : Z)) isometry_subtype_coe
    rw [ProbabilityMeasure.map_map μ measurable_subtype_coe hf.continuous.measurable,
      ProbabilityMeasure.map_map ν measurable_subtype_coe hg.continuous.measurable] at hh
    exact hh.symm
  have h := lowerSemicontinuous_wassersteinOnePrimal.comp hc
  simpa only [Function.comp_def, heq] using h
end MeasureTheory.ProbabilityMeasure
