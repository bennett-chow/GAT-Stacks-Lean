import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # Interiors transported inside a partial homeomorphism's source -/
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set contained in the source has its actual ambient interior transported
to the ambient interior of its image. No closedness or compactness is needed. -/
theorem image_interior_of_subset_source (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ e.source) :
    e '' interior s = interior (e '' s) := by
  have ht : e '' s ⊆ e.target := by
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hs hx)
  have h : e.IsImage s (e '' s) := by
    apply IsImage.of_image_eq
    rw [inter_eq_right.mpr hs,inter_eq_right.mpr ht]
  have he := h.interior.image_eq
  simpa only [inter_eq_right.mpr (interior_subset.trans hs),
    inter_eq_right.mpr (interior_subset.trans ht)] using he

end OpenPartialHomeomorph
