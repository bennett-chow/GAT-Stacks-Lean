/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Rectifiable.Transport

/-! Intrinsic rectifiability of arbitrary subsets of a rectifiable ambient set.
Ambient measurability is not required for the smaller subset: the output is
rectifiability in its own metric, exactly as in CJN Definition 1.8. -/

noncomputable section
open Set MeasureTheory
open scoped MeasureTheory

namespace Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {k : ℕ} {s t : Set X}

/-- Restrict charts intrinsically, even if the smaller subset is not ambient
Hausdorff-measurable. The isometric inclusion preserves Hausdorff null sets. -/
theorem CountablyRectifiable.intrinsic_subset (hs : CountablyRectifiable k s) (ht : t ⊆ s) :
    IsCountablyRectifiableSpace k t := by
  have h := hs.preimage_isometry (isometry_subtype_coe : Isometry (Subtype.val : t → X))
  have he : (Subtype.val : t → X) ⁻¹' s = univ := by
    ext x
    simp only [mem_preimage, mem_univ, iff_true]
    exact ht x.property
  simpa only [he, IsCountablyRectifiableSpace] using h

/-- A countable ambient rectifiable cover gives intrinsic rectifiability of any
covered subset, with no hidden ambient measurability hypothesis on that subset. -/
theorem intrinsic_rectifiable_of_countable_cover {ι : Type*} [Countable ι] {c : ι → Set X}
    (hc : ∀ i, CountablyRectifiable k (c i)) (hs : s ⊆ ⋃ i, c i) :
    IsCountablyRectifiableSpace k s :=
  (CountablyRectifiable.iUnion hc).intrinsic_subset hs

end Metric
