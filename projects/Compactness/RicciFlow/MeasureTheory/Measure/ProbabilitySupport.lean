/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support

/-!
# The canonical probability measure on its support
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.ProbabilityMeasure
/-- The probability measure restricted to its closed conull support, regarded
as a probability on that subspace. -/
noncomputable def onSupport
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (μ : Measure X).support :=
  ⟨(μ : Measure X).comap Subtype.val,
    (MeasurableEmbedding.subtype_coe
      Measure.isClosed_support.measurableSet).isProbabilityMeasure_comap
      (by
        filter_upwards [(μ : Measure X).support_mem_ae] with x hx
        exact ⟨⟨x, hx⟩, rfl⟩)⟩

/-- The support inclusion pushes the support probability back to the original. -/
theorem onSupport_map_subtype
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X] (μ : ProbabilityMeasure X) :
    μ.onSupport.map Subtype.val = μ := by
  apply Subtype.ext
  change ((μ : Measure X).comap Subtype.val).map Subtype.val = (μ : Measure X)
  rw [map_comap_subtype_coe Measure.isClosed_support.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (μ : Measure X).support_mem_ae

instance onSupport_isOpenPosMeasure
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X] (μ : ProbabilityMeasure X) :
    (μ.onSupport : Measure (μ : Measure X).support).IsOpenPosMeasure where
  open_pos S hS hne := by
    obtain ⟨U, hU, hUS⟩ := isOpen_induced_iff.mp hS
    obtain ⟨x, hx⟩ := hne
    have hxU : (x : X) ∈ U := by
      change x ∈ Subtype.val ⁻¹' U
      rw [hUS]
      exact hx
    have hpos : 0 < (μ : Measure X) U :=
      (Measure.mem_support_iff_forall x.val).mp x.property U (hU.mem_nhds hxU)
    change (μ : Measure X).comap Subtype.val S ≠ 0
    rw [(MeasurableEmbedding.subtype_coe
      (show MeasurableSet (μ : Measure X).support from
        Measure.isClosed_support.measurableSet)).comap_apply,
      ← hUS, image_preimage_eq_inter_range, Subtype.range_coe]
    have heq : (μ : Measure X) (U ∩ (μ : Measure X).support) = (μ : Measure X) U := by
      apply measure_congr
      filter_upwards [(μ : Measure X).support_mem_ae] with y hy
      simp only [mem_inter_iff, hy, and_true]
    rw [heq]
    exact hpos.ne'
end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.Measure
instance completeSpace_support
    {X : Type*} [UniformSpace X] [CompleteSpace X] [MeasurableSpace X] (μ : Measure X) :
    CompleteSpace μ.support := isClosed_support.isComplete.completeSpace_coe
end MeasureTheory.Measure
