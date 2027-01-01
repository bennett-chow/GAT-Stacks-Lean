/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Mixture
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric

/-!
# Primal transport between mixtures in arbitrary metric ambients

Two kernel mixtures of one probability measure are pushed isometrically into an
arbitrary Borel metric ambient. The comparison of mixtures is carried out on the
union of the two source images, which is complete and separable, and transported
back. No completeness or separability of the ambient and no finite moment is
required; infinite costs are allowed.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- Primal transport between pushforwards through a complete separable subtype agrees with
the transport computed inside the subtype. -/
private theorem map_subtype_coe_cost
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

/-- Pushing a kernel mixture forward is mixing the pushed-forward kernel. -/
private theorem comp_toProbabilityMeasure_map {W X S : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace S] (ρ : ProbabilityMeasure W) (κ : Kernel W X)
    [IsMarkovKernel κ] {f : X → S} (hf : Measurable f) [IsMarkovKernel (κ.map f)] :
    (κ ∘ₘ (ρ : Measure W)).toProbabilityMeasure.map f =
      (κ.map f ∘ₘ (ρ : Measure W)).toProbabilityMeasure :=
  Subtype.ext (Measure.map_comp _ κ hf)

/-- A row of a pushed-forward kernel is the pushforward of the row. -/
private theorem map_apply_toProbabilityMeasure {W X S : Type*} [MeasurableSpace W]
    [MeasurableSpace X] [MeasurableSpace S] (κ : Kernel W X) [IsMarkovKernel κ]
    {f : X → S} (hf : Measurable f) [IsMarkovKernel (κ.map f)] (w : W) :
    (κ.map f w).toProbabilityMeasure = (κ w).toProbabilityMeasure.map f :=
  Subtype.ext (Kernel.map_apply κ hf w)

/-- Embedded primal transport between two kernel mixtures of one probability is at most the
average embedded transport between the rows; the ambient is arbitrary. -/
theorem wassersteinOnePrimal_map_mixtures_le_lintegral
    {X Y W Z : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace W]
    (ρ : ProbabilityMeasure W) (κ : Kernel W X) (η : Kernel W Y)
    [IsMarkovKernel κ] [IsMarkovKernel η] {i : X → Z} {j : Y → Z}
    (hi : Isometry i) (hj : Isometry j) :
    wassersteinOnePrimal ((κ ∘ₘ (ρ : Measure W)).toProbabilityMeasure.map i)
        ((η ∘ₘ (ρ : Measure W)).toProbabilityMeasure.map j) ≤
      ∫⁻ w, wassersteinOnePrimal ((κ w).toProbabilityMeasure.map i)
        ((η w).toProbabilityMeasure.map j) ∂(ρ : Measure W) := by
  let S : Set Z := range i ∪ range j
  have hSc : IsComplete S :=
    hi.isUniformInducing.isComplete_range.union hj.isUniformInducing.isComplete_range
  have hSs : IsSeparable S := (isSeparable_range hi.continuous).union
    (isSeparable_range hj.continuous)
  have : CompleteSpace S := hSc.completeSpace_coe
  have : SeparableSpace S := hSs.separableSpace
  let f : X → S := fun x => ⟨i x, Or.inl (mem_range_self x)⟩
  let g : Y → S := fun y => ⟨j y, Or.inr (mem_range_self y)⟩
  have hf : Measurable f := (show Isometry f from fun x y => hi x y).continuous.measurable
  have hg : Measurable g := (show Isometry g from fun x y => hj x y).continuous.measurable
  have : IsMarkovKernel (κ.map f) := Kernel.IsMarkovKernel.map κ hf
  have : IsMarkovKernel (η.map g) := Kernel.IsMarkovKernel.map η hg
  calc
    _ = wassersteinOnePrimal ((κ ∘ₘ (ρ : Measure W)).toProbabilityMeasure.map f)
          ((η ∘ₘ (ρ : Measure W)).toProbabilityMeasure.map g) :=
      map_subtype_coe_cost _ _ hf hg
    _ = wassersteinOnePrimal (κ.map f ∘ₘ (ρ : Measure W)).toProbabilityMeasure
          (η.map g ∘ₘ (ρ : Measure W)).toProbabilityMeasure := by
      rw [comp_toProbabilityMeasure_map ρ κ hf, comp_toProbabilityMeasure_map ρ η hg]
    _ ≤ ∫⁻ w, wassersteinOnePrimal (κ.map f w).toProbabilityMeasure
          (η.map g w).toProbabilityMeasure ∂(ρ : Measure W) :=
      wassersteinOnePrimal_mixtures_le_lintegral ρ (κ.map f) (η.map g)
    _ = _ := lintegral_congr fun w => by
      rw [map_apply_toProbabilityMeasure κ hf w, map_apply_toProbabilityMeasure η hg w]
      exact (map_subtype_coe_cost _ _ hf hg).symm

end MeasureTheory.ProbabilityMeasure
