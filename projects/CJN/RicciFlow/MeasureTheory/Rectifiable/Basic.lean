/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!+# Countable rectifiability by bi-Lipschitz charts

The chart direction is from a subset of the metric space into Euclidean space,
as in Cheeger–Jiang–Naber, source label `d:rectifiable`. A chart need not be onto
all of Euclidean space. Hausdorff measurability means measurability in the
completion of Hausdorff measure, represented by `NullMeasurableSet`.

We use Mathlib's diameter-power normalization of Hausdorff measure. The null
sets, hence this rectifiability predicate, do not depend on the usual positive
dimensional normalization factor.
-/

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal MeasureTheory

namespace Metric

variable {X : Type*} [MetricSpace X] {k : ℕ} {s t : Set X}

/-- A bi-Lipschitz chart of a set into `k`-dimensional Euclidean space. The two
finite constants are independent; no prescribed uniform distortion is required. -/
def HasEuclideanChart (k : ℕ) (s : Set X) : Prop :=
  ∃ (f : s → EuclideanSpace ℝ (Fin k)) (K L : ℝ≥0),
    LipschitzWith K f ∧ AntilipschitzWith L f

/-- A chart restricts to any subset of its domain. -/
theorem HasEuclideanChart.mono (hs : HasEuclideanChart k s) (ht : t ⊆ s) :
    HasEuclideanChart k t := by
  obtain ⟨f, K, L, hf, hf'⟩ := hs
  refine ⟨fun x => f ⟨x, ht x.property⟩, K, L, ?_, ?_⟩
  · intro x y
    exact hf ⟨x, ht x.property⟩ ⟨y, ht y.property⟩
  · intro x y
    exact hf' ⟨x, ht x.property⟩ ⟨y, ht y.property⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- Countably `k`-rectifiable: countably many Hausdorff-measurable subsets with
bi-Lipschitz Euclidean charts cover the set except for a Hausdorff-null remainder.
Using a countable family of sets avoids choosing an arbitrary enumeration. -/
def CountablyRectifiable (k : ℕ) (s : Set X) : Prop :=
  ∃ c : Set (Set X), c.Countable ∧
    (∀ t ∈ c, t ⊆ s ∧ NullMeasurableSet t μH[(k : ℝ)] ∧ HasEuclideanChart k t) ∧
    μH[(k : ℝ)] (s \ ⋃₀ c) = 0

/-- A Hausdorff-null set is rectifiable, with no charts required. -/
theorem CountablyRectifiable.of_measure_zero (hs : μH[(k : ℝ)] s = 0) :
    CountablyRectifiable k s := by
  refine ⟨∅, countable_empty, by simp, ?_⟩
  simpa using hs

@[simp] theorem countablyRectifiable_empty (k : ℕ) :
    CountablyRectifiable k (∅ : Set X) :=
  CountablyRectifiable.of_measure_zero (by simp)

/-- A measurable set with one bi-Lipschitz chart is rectifiable. -/
theorem HasEuclideanChart.countablyRectifiable (hs : HasEuclideanChart k s)
    (hm : NullMeasurableSet s μH[(k : ℝ)]) : CountablyRectifiable k s := by
  refine ⟨{s}, countable_singleton s, ?_, by simp⟩
  intro t ht
  rcases mem_singleton_iff.mp ht with rfl
  exact ⟨Subset.rfl, hm, hs⟩

/-- In the measurable-chart convention, a rectifiable set is Hausdorff measurable. -/
theorem CountablyRectifiable.nullMeasurableSet (hs : CountablyRectifiable k s) :
    NullMeasurableSet s μH[(k : ℝ)] := by
  obtain ⟨c, hc, hchart, hnull⟩ := hs
  have hsub : ⋃₀ c ⊆ s := sUnion_subset fun t ht => (hchart t ht).1
  have hu := (NullMeasurableSet.sUnion hc fun t ht => (hchart t ht).2.1).union
    (NullMeasurableSet.of_null hnull)
  rwa [union_sdiff_cancel hsub] at hu

/-- Every Hausdorff-measurable subset of a rectifiable set is rectifiable. -/
theorem CountablyRectifiable.mono (hs : CountablyRectifiable k s) (hts : t ⊆ s)
    (ht : NullMeasurableSet t μH[(k : ℝ)]) : CountablyRectifiable k t := by
  obtain ⟨c, hc, hchart, hnull⟩ := hs
  refine ⟨(fun u => u ∩ t) '' c, hc.image _, ?_, ?_⟩
  · rintro u ⟨a, ha, rfl⟩
    exact ⟨inter_subset_right, (hchart a ha).2.1.inter ht,
      (hchart a ha).2.2.mono inter_subset_left⟩
  · apply measure_mono_null (t := s \ ⋃₀ c) _ hnull
    intro x hx
    refine ⟨hts hx.1, ?_⟩
    rintro ⟨a, ha, hxa⟩
    exact hx.2 (mem_sUnion.mpr ⟨a ∩ t, mem_image_of_mem _ ha, hxa, hx.1⟩)

/-- Countably many rectifiable sets have a rectifiable union. This is the
measure-theoretic assembly step in passing from quantitative to classical strata. -/
theorem CountablyRectifiable.iUnion {ι : Type*} [Countable ι] {s : ι → Set X}
    (hs : ∀ i, CountablyRectifiable k (s i)) : CountablyRectifiable k (⋃ i, s i) := by
  classical
  choose c hc hchart hnull using hs
  refine ⟨⋃ i, c i, countable_iUnion hc, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact ⟨(hchart i t hi).1.trans (subset_iUnion s i), (hchart i t hi).2⟩
  · apply measure_mono_null (t := ⋃ i, s i \ ⋃₀ c i) _
      (measure_iUnion_null_iff.mpr hnull)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    refine mem_iUnion.mpr ⟨i, hi, ?_⟩
    rintro ⟨t, ht, hxt⟩
    exact hx.2 (mem_sUnion.mpr ⟨t, mem_iUnion.mpr ⟨i, ht⟩, hxt⟩)

end Metric
