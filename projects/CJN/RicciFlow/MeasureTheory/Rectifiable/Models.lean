/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Rectifiable.Transport
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Euclidean and zero-dimensional models of the rectifiability definition. -/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory NNReal ENNReal

namespace Metric
variable {X : Type*} [MetricSpace X] {k : ℕ} {s : Set X}

theorem HasEuclideanChart.of_subsingleton (hs : s.Subsingleton) : HasEuclideanChart k s := by
  let : Subsingleton s := (Set.subsingleton_coe s).mpr hs
  exact ⟨fun _ => 0, 0, 0, LipschitzWith.const _, AntilipschitzWith.of_subsingleton⟩

/-- A chart into the zero-dimensional Euclidean space has at most one point. -/
theorem HasEuclideanChart.subsingleton (hs : HasEuclideanChart 0 s) : s.Subsingleton := by
  obtain ⟨f, K, L, _, hf⟩ := hs
  intro x hx y hy
  exact congrArg Subtype.val (hf.injective (Subsingleton.elim (f ⟨x, hx⟩) (f ⟨y, hy⟩)))

theorem hasEuclideanChart_euclidean (k : ℕ) (s : Set (EuclideanSpace ℝ (Fin k))) :
    HasEuclideanChart k s :=
  ⟨Subtype.val, 1, 1, isometry_subtype_coe.lipschitzWith,
    isometry_subtype_coe.antilipschitzWith⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- Every countable set is countably rectifiable in every nonnegative dimension. -/
theorem CountablyRectifiable.of_countable (hs : s.Countable) : CountablyRectifiable k s := by
  let : Countable s := hs.to_subtype
  have h (x : s) : CountablyRectifiable k ({(x : X)} : Set X) :=
    (HasEuclideanChart.of_subsingleton subsingleton_singleton).countablyRectifiable
      (measurableSet_singleton (x : X)).nullMeasurableSet
  have he : (⋃ x : s, ({(x : X)} : Set X)) = s := by ext x; simp
  rw [← he]
  exact CountablyRectifiable.iUnion h

/-- Zero-dimensional rectifiability is precisely countability. The Hausdorff-null
remainder is empty in dimension zero, not merely negligible. -/
theorem countablyRectifiable_zero_iff : CountablyRectifiable 0 s ↔ s.Countable := by
  constructor
  · rintro ⟨c, hc, hchart, hnull⟩
    have hu : (⋃₀ c).Countable := hc.sUnion fun t ht => (hchart t ht).2.2.subsingleton.countable
    apply hu.mono
    intro x hx
    by_contra hxc
    have hm := one_le_hausdorffMeasure_zero_of_nonempty
      (show (s \ ⋃₀ c).Nonempty from ⟨x, hx, hxc⟩)
    simp only [Nat.cast_zero] at hnull
    rw [hnull] at hm
    exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1)) hm
  · exact CountablyRectifiable.of_countable

theorem countablyRectifiable_euclidean_iff (k : ℕ) (s : Set (EuclideanSpace ℝ (Fin k))) :
    CountablyRectifiable k s ↔ NullMeasurableSet s μH[(k : ℝ)] :=
  ⟨CountablyRectifiable.nullMeasurableSet, (hasEuclideanChart_euclidean k s).countablyRectifiable⟩

/-- Every subset of Euclidean space is intrinsically rectifiable, irrespective of
its ambient measurability. This distinguishes the two definitions correctly. -/
theorem isCountablyRectifiableSpace_euclidean_subset (k : ℕ)
    (s : Set (EuclideanSpace ℝ (Fin k))) : IsCountablyRectifiableSpace k s := by
  have hu : CountablyRectifiable k (univ : Set (EuclideanSpace ℝ (Fin k))) :=
    (countablyRectifiable_euclidean_iff k univ).mpr MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ, IsCountablyRectifiableSpace] using
    hu.preimage_isometry
      (isometry_subtype_coe : Isometry (Subtype.val : s → EuclideanSpace ℝ (Fin k)))

end Metric
