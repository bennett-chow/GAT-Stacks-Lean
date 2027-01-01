import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Measurable images under the genuine inverse of an open partial homeomorphism. -/
open Set MeasureTheory
namespace OpenPartialHomeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Measurable subsets of the source have measurable images, using the actual inverse. -/
theorem measurableSet_image_of_subset_source (e : OpenPartialHomeomorph X Y)
    {B : Set X} (hB : MeasurableSet B) (hBs : B ⊆ e.source) : MeasurableSet (e '' B) := by
  have hc : Continuous (fun y : e.target => e.symm y) :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
  have hm := e.open_target.measurableSet.subtype_image (hB.preimage hc.measurable)
  convert hm using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨e x, e.map_source (hBs hx)⟩, ?_, rfl⟩
    change e.symm (e x) ∈ B
    rwa [e.left_inv (hBs hx)]
  · rintro ⟨⟨y, hy⟩, hb, rfl⟩
    exact ⟨e.symm y, hb, e.right_inv hy⟩

end OpenPartialHomeomorph
