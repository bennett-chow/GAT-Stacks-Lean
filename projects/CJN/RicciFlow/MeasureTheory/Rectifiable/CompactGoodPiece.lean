/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Rectifiable.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-! Compact extraction from a finite-measure good chart. The ambient measure
need not be globally finite or locally finite: its restriction to the good
piece supplies the regular finite measure. The extra exceptional mass is kept
explicit. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [SigmaCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Compact approximation using only finiteness on the given Borel set. -/
theorem exists_compact_subset_sdiff_lt_of_finite (μ : Measure X) {A : Set X}
    (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, K ⊆ A ∧ IsCompact K ∧ μ (A \ K) < ε := by
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hfin
  have hfin' : (μ.restrict A) A ≠ ⊤ := by simpa using hfin
  obtain ⟨K, hKA, hK, hloss⟩ := hA.exists_isCompact_sdiff_lt hfin' hε
  refine ⟨K, hKA, hK, ?_⟩
  simpa only [Measure.restrict_apply' hA, inter_eq_left.mpr sdiff_subset] using hloss

end MeasureTheory

namespace Metric
variable {X : Type*} [MetricSpace X] [SigmaCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {k : ℕ} {A : Set X}

/-- Compact extraction retains the original chart by restriction. -/
theorem HasEuclideanChart.exists_compact_subset_sdiff_lt
    (hchart : HasEuclideanChart k A) (μ : Measure X)
    (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, K ⊆ A ∧ IsCompact K ∧ HasEuclideanChart k K ∧ μ (A \ K) < ε := by
  obtain ⟨K, hKA, hK, hloss⟩ := exists_compact_subset_sdiff_lt_of_finite μ hA hfin hε
  exact ⟨K, hKA, hK, hchart.mono hKA, hloss⟩

/-- Extracting a compact chart costs at most one additional prescribed error
budget. No closedness of the original good piece is assumed. -/
theorem HasEuclideanChart.exists_compact_good_subset
    (hchart : HasEuclideanChart k A) (μ : Measure X)
    (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) {S : Set X} {B ε : ℝ≥0∞}
    (hB : B ≠ ⊤) (hε : ε ≠ 0) (hbound : μ (S \ A) ≤ B) :
    ∃ K, K ⊆ A ∧ IsCompact K ∧ HasEuclideanChart k K ∧ μ (S \ K) < B + ε := by
  classical
  obtain ⟨K, hKA, hK, hchartK, hAK⟩ := hchart.exists_compact_subset_sdiff_lt μ hA hfin hε
  refine ⟨K, hKA, hK, hchartK, ?_⟩
  have hcover : S \ K ⊆ (S \ A) ∪ (A \ K) := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inr ⟨hxA, hx.2⟩
    · exact Or.inl ⟨hx.1, hxA⟩
  exact ((measure_mono hcover).trans (measure_union_le _ _)).trans_lt
    (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hB hbound) hbound hAK)

end Metric
