/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
/-! # An actual probability on a prescribed support -/
universe u v w
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- An actual probability supported in another probability's support lifts to that
prescribed carrier, with its exact original pushforward. -/
theorem exists_probability_lift_to_support
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [HereditarilyLindelofSpace Z] (ρ σ : ProbabilityMeasure Z)
    (hs : (ρ : Measure Z).support ⊆ (σ : Measure Z).support) :
    ∃ q : ProbabilityMeasure (σ : Measure Z).support, q.map Subtype.val = ρ := by
  have hfull : ∀ᵐ z ∂(ρ : Measure Z), z ∈ (σ : Measure Z).support := by
    filter_upwards [(ρ : Measure Z).support_mem_ae] with z hz
    exact hs hz
  let q : ProbabilityMeasure (σ : Measure Z).support :=
    ⟨(ρ : Measure Z).comap Subtype.val,
      (MeasurableEmbedding.subtype_coe
        Measure.isClosed_support.measurableSet).isProbabilityMeasure_comap
        (by filter_upwards [hfull] with z hz; exact ⟨⟨z, hz⟩, rfl⟩)⟩
  refine ⟨q, Subtype.ext ?_⟩
  change ((ρ : Measure Z).comap Subtype.val).map (Subtype.val : (σ : Measure Z).support → Z) = _
  rw [map_comap_subtype_coe Measure.isClosed_support.measurableSet,
    Measure.restrict_eq_self_of_ae_mem hfull]
  rfl
end MeasureTheory.ProbabilityMeasure
