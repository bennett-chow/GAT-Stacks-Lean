/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! # Null-measurable sets squeezed between conull pieces
A subset of a null-measurable set that misses only a null part of it is null-measurable. On the
real line this applies to the set of times of a window lying in two conull ambient sets and in a
truncation that contains every time of one of them before a time `T` and no time after `T`.
-/
open Set
namespace MeasureTheory

/-- A subset of a null-measurable set whose complement in it is null is null-measurable. -/
theorem NullMeasurableSet.of_subset_of_null_diff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (ht : NullMeasurableSet t μ) (hst : s ⊆ t)
    (h : μ (t \ s) = 0) : NullMeasurableSet s μ :=
  ht.congr (ae_eq_set.mpr ⟨h, by rw [sdiff_eq_empty.mpr hst, measure_empty]⟩)

/-- Let `S` contain every time of `Q` before `T` and no time after `T`. Then the times of a
null-measurable real set `W` lying in `A` and in `S` form a null-measurable set, provided the
times of `W` outside `A` and outside `Q` are null. -/
theorem nullMeasurableSet_inter_inter_of_Iio_subset {A S Q W : Set ℝ} {T : ℝ}
    (hW : NullMeasurableSet W volume) (hA : volume (W \ A) = 0) (hQ : volume (W \ Q) = 0)
    (hpast : Q ∩ Iio T ⊆ S) (hle : S ⊆ Iic T) : NullMeasurableSet ((A ∩ S) ∩ W) volume := by
  refine (hW.inter measurableSet_Iic.nullMeasurableSet).of_subset_of_null_diff
    (fun s hs => ⟨hs.2, hle hs.1.2⟩) (measure_mono_null (fun s hs => ?_)
      (measure_union_null (measure_union_null hA hQ) (measure_singleton T)))
  by_cases hsA : s ∈ A
  · by_cases hsQ : s ∈ Q
    · rcases (mem_Iic.mp hs.1.2).lt_or_eq with hsT | hsT
      · exact absurd ⟨⟨hsA, hpast ⟨hsQ, hsT⟩⟩, hs.1.1⟩ hs.2
      · exact Or.inr hsT
    · exact Or.inl (Or.inr ⟨hs.1.1, hsQ⟩)
  · exact Or.inl (Or.inl ⟨hs.1.1, hsA⟩)

end MeasureTheory
