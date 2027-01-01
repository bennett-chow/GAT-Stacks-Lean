/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.OptimalEmbeddedCoupling
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient
import RicciFlow.MeasureTheory.Measure.ProbabilityMap
/-! # Optimal couplings of isometrically embedded probabilities in arbitrary ambients
The ambient metric space need not be complete or separable. The union of the two complete
separable embedded ranges carries the transport problem, so an actual coupling of the original
probabilities attains the ambient transport cost of their images, including infinite costs.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure

/-- An actual coupling of two complete separable source probabilities attains the transport
cost of their isometric images in an arbitrary Borel metric ambient. -/
theorem exists_isCoupling_lintegral_edist_eq_of_isometry
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {i : X → Z} {j : Y → Z}
    (hi : Isometry i) (hj : Isometry j) :
    ∃ q : Measure (X × Y), q.IsCoupling (μ : Measure X) (ν : Measure Y) ∧
      (∫⁻ p, edist (i p.1) (j p.2) ∂q) = wassersteinOnePrimal (μ.map i) (ν.map j) := by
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
  obtain ⟨q, hq, hcost⟩ := exists_isCoupling_lintegral_embedded_edist_eq μ ν f g
    hf.isClosedEmbedding.measurableEmbedding hg.isClosedEmbedding.measurableEmbedding
  have hS := wassersteinOnePrimal_map_eq_of_complete_source (μ.map f) (ν.map g)
    (f := fun z : S => (z : Z)) isometry_subtype_coe
  rw [ProbabilityMeasure.map_map μ measurable_subtype_coe hf.continuous.measurable,
    ProbabilityMeasure.map_map ν measurable_subtype_coe hg.continuous.measurable] at hS
  exact ⟨q, hq, hcost.trans hS.symm⟩
end MeasureTheory.ProbabilityMeasure
