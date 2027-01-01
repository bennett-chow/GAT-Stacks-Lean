/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.SupportMap
/-! # Exact support under a closed embedding
The source support is conull. Closedness and continuity identify the target
support exactly, without a separability assumption on the ambient target.
-/
open MeasureTheory Set Filter
namespace MeasureTheory.Measure
/-- A closed embedding carries the entire measure support to exactly the
support of the pushforward. The ambient need not be Lindelof. -/
theorem support_map_of_isClosedEmbedding
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HereditarilyLindelofSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Topology.IsClosedEmbedding f) :
    (μ.map f).support = f '' μ.support := by
  have hclosed : IsClosed (f '' μ.support) := hf.isClosedMap _ isClosed_support
  apply Subset.antisymm
  · apply support_subset_of_isClosed hclosed
    apply (ae_map_iff hf.continuous.measurable.aemeasurable hclosed.measurableSet).mpr
    exact (show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae).mono
      (fun x hx => mem_image_of_mem f hx)
  · rintro y ⟨x, hx, rfl⟩
    exact mem_support_map_of_continuous μ hf.continuous hx
end MeasureTheory.Measure
