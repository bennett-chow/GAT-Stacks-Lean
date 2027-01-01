/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
import Mathlib.Probability.Kernel.Composition.MapComap
/-! # Actual Markov kernels with values in a prescribed probability support -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace ProbabilityTheory.Kernel
variable {X Z : Type*} [MeasurableSpace X]
  [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [HereditarilyLindelofSpace Z]
/-- Construct a Markov kernel with values in the prescribed probability support.
Every row maps back exactly to the original row; no source topology is required. -/
theorem exists_markov_lift_to_support (κ : Kernel X Z) [IsMarkovKernel κ]
    (σ : ProbabilityMeasure Z) (hs : ∀ x, (κ x).support ⊆ (σ : Measure Z).support) :
    ∃ (β : Kernel X (σ : Measure Z).support) (_ : IsMarkovKernel β),
      ∀ x, (β x).map Subtype.val = κ x := by
  let S := (σ : Measure Z).support
  have hS : MeasurableSet S := Measure.isClosed_support.measurableSet
  have hfull (x : X) : ∀ᵐ z ∂κ x, z ∈ S := by
    filter_upwards [(κ x).support_mem_ae] with z hz
    exact hs x hz
  let β := κ.comapRight (MeasurableEmbedding.subtype_coe hS)
  have hβ : IsMarkovKernel β := by
    apply Kernel.IsMarkovKernel.comapRight
    intro x
    rw [Subtype.range_coe]
    exact (prob_compl_eq_zero_iff hS).mp (ae_iff.mp (hfull x))
  refine ⟨β, hβ, fun x => ?_⟩
  change ((κ x).comap Subtype.val).map (Subtype.val : S → Z) = κ x
  rw [map_comap_subtype_coe hS, Measure.restrict_eq_self_of_ae_mem (hfull x)]
end ProbabilityTheory.Kernel
