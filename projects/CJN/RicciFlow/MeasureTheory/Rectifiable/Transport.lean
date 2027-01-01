/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Rectifiable.Assembly
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!+# Intrinsic and ambient rectifiability

Hausdorff measure is invariant under isometries. To transport measurable charts
to an ambient space one must also control measurability of their images. This
condition is automatic for the inclusion of a Hausdorff-measurable subset.

The final equivalence identifies the ambient predicate with the paper's
intrinsic metric-space definition on every Hausdorff-measurable set. We do not
assert that an arbitrary nonmeasurable subset satisfies the ambient predicate.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal MeasureTheory

namespace Isometry
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y} {d : ℝ}

/-- Isometries preserve Hausdorff null sets under inverse image. -/
theorem quasiMeasurePreserving_hausdorffMeasure (hf : Isometry f) (hd : 0 ≤ d) :
    QuasiMeasurePreserving f μH[d] μH[d] := by
  refine ⟨hf.continuous.measurable, ?_⟩
  rw [hf.map_hausdorffMeasure (Or.inl hd)]
  exact Measure.absolutelyContinuous_restrict

/-- With null-measurable images of measurable sets, pulling back ambient
Hausdorff measure gives exactly the intrinsic Hausdorff measure. -/
theorem comap_hausdorffMeasure (hf : Isometry f) (hd : 0 ≤ d)
    (himage : ∀ s : Set X, MeasurableSet s → NullMeasurableSet (f '' s) μH[d]) :
    (μH[d] : Measure Y).comap f = (μH[d] : Measure X) := by
  ext s hs
  rw [Measure.comap_apply₀ f μH[d] hf.injective himage hs.nullMeasurableSet,
    hf.hausdorffMeasure_image (Or.inl hd)]

end Isometry

namespace Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {k : ℕ} {s : Set X}

/-- A Euclidean chart transports across an isometry onto its image. -/
theorem HasEuclideanChart.image_isometry (hs : HasEuclideanChart k s)
    {f : X → Y} (hf : Isometry f) : HasEuclideanChart k (f '' s) := by
  let e : s ≃ᵢ f '' s :=
    { toEquiv := Equiv.Set.image f s hf.injective
      isometry_toFun := fun x y => hf x y }
  obtain ⟨g, K, L, hg, hg'⟩ := hs
  refine ⟨g ∘ e.symm, K, L, ?_, ?_⟩
  · simpa using hg.comp e.symm.isometry.lipschitzWith
  · simpa using hg'.comp e.symm.isometry.antilipschitzWith

/-- Pull back a chart along an isometry, restricting its domain as needed. -/
theorem HasEuclideanChart.preimage_isometry {s : Set Y} (hs : HasEuclideanChart k s)
    {f : X → Y} (hf : Isometry f) : HasEuclideanChart k (f ⁻¹' s) := by
  obtain ⟨g, K, L, hg, hg'⟩ := hs
  let f' : (f ⁻¹' s) → s := fun x => ⟨f x, x.property⟩
  have hf' : Isometry f' := fun x y => hf x y
  refine ⟨g ∘ f', K, L, ?_, ?_⟩
  · simpa using hg.comp hf'.lipschitzWith
  · simpa using hg'.comp hf'.antilipschitzWith

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem CountablyRectifiable.image_isometry (hs : CountablyRectifiable k s)
    {f : X → Y} (hf : Isometry f)
    (himage : ∀ t : Set X, MeasurableSet t → NullMeasurableSet (f '' t) μH[(k : ℝ)]) :
    CountablyRectifiable k (f '' s) := by
  obtain ⟨c, hc, hchart, hnull⟩ := hs
  have hcomap := hf.comap_hausdorffMeasure (Nat.cast_nonneg k) himage
  refine ⟨(fun t => f '' t) '' c, hc.image _, ?_, ?_⟩
  · rintro t ⟨a, ha, rfl⟩
    refine ⟨image_mono (hchart a ha).1, ?_, (hchart a ha).2.2.image_isometry hf⟩
    apply NullMeasurableSet.image f μH[(k : ℝ)] hf.injective himage
    rw [hcomap]
    exact (hchart a ha).2.1
  · have hn : μH[(k : ℝ)] (f '' (s \ ⋃₀ c)) = 0 := by
      rw [hf.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg k)), hnull]
    apply measure_mono_null (t := f '' (s \ ⋃₀ c)) _ hn
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rintro ⟨a, ha, hxa⟩
    exact hy (mem_sUnion.mpr ⟨f '' a, mem_image_of_mem _ ha, mem_image_of_mem _ hxa⟩)

theorem CountablyRectifiable.preimage_isometry {s : Set Y}
    (hs : CountablyRectifiable k s) {f : X → Y} (hf : Isometry f) :
    CountablyRectifiable k (f ⁻¹' s) := by
  obtain ⟨c, hc, hchart, hnull⟩ := hs
  have hq := hf.quasiMeasurePreserving_hausdorffMeasure (Nat.cast_nonneg k)
  refine ⟨(fun t => f ⁻¹' t) '' c, hc.image _, ?_, ?_⟩
  · rintro t ⟨a, ha, rfl⟩
    exact ⟨preimage_mono (hchart a ha).1, (hchart a ha).2.1.preimage hq,
      (hchart a ha).2.2.preimage_isometry hf⟩
  · apply measure_mono_null (t := f ⁻¹' (s \ ⋃₀ c)) _ (hq.preimage_null hnull)
    intro x hx
    refine ⟨hx.1, ?_⟩
    rintro ⟨a, ha, hxa⟩
    exact hx.2 (mem_sUnion.mpr ⟨f ⁻¹' a, mem_image_of_mem _ ha, hxa⟩)

/-- For Hausdorff-measurable subsets, ambient rectifiability is exactly intrinsic
rectifiability of the subtype with its inherited distance. This reconciles
`CountablyRectifiable` with CJN Definition 1.8. -/
theorem countablyRectifiable_iff_intrinsic (hs : NullMeasurableSet s μH[(k : ℝ)]) :
    CountablyRectifiable k s ↔ IsCountablyRectifiableSpace k s := by
  constructor
  · intro h
    simpa only [IsCountablyRectifiableSpace, Subtype.coe_preimage_self] using
      h.preimage_isometry (isometry_subtype_coe : Isometry (Subtype.val : s → X))
  · intro h
    have hi := h.image_isometry (isometry_subtype_coe : Isometry (Subtype.val : s → X))
      (fun t ht => MeasurableSet.nullMeasurableSet_subtype_coe hs ht)
    simpa only [image_univ, Subtype.range_coe] using hi

end Metric
