/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Separation.Basic
/-! # Large compact continuity sets retaining a prescribed finite set -/
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory
/-- A real function on a measurable finite-volume real time set, continuous
except at countably many relative-domain points, has compact continuity subsets
containing ANY prescribed finite set and with arbitrarily small measure complement. -/
theorem exists_compact_continuity_superset_finite
    {I J : Set ℝ} (hI : MeasurableSet I) (hfin : volume I ≠ ∞)
    (hJ : J.Finite) (hJI : J ⊆ I) (f : I → ℝ)
    (hf : {t | ¬ ContinuousAt f t}.Countable) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ I ∧ J ⊆ K ∧
      ContinuousOn f {t | (t : ℝ) ∈ K} ∧ volume (I \ K) < ε := by
  let B : Set ℝ := Subtype.val '' {t : I | ¬ ContinuousAt f t}
  have hB : B.Countable := hf.image Subtype.val
  have hBnull : volume B = 0 := hB.measure_zero volume
  obtain ⟨C,hC,hCc,hvol⟩ := (hI.diff hB.measurableSet).exists_isCompact_sdiff_lt
    (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)) hε
  refine ⟨C ∪ J,hCc.union hJ.isCompact,union_subset (hC.trans sdiff_subset) hJI,
    subset_union_right,?_,?_⟩
  · have hfc : ContinuousOn f {t | (t : ℝ) ∈ C} := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      by_contra hn
      exact (hC ht).2 ⟨t,hn,rfl⟩
    have hfj : ContinuousOn f {t : I | (t : ℝ) ∈ J} :=
      (hJ.preimage Subtype.val_injective.injOn).continuousOn f
    exact hfc.union_of_isClosed hfj
      (hCc.isClosed.preimage continuous_subtype_val)
      (hJ.isClosed.preimage continuous_subtype_val)
  · have hsub : I \ (C ∪ J) ⊆ ((I \ B) \ C) ∪ B := by
      intro t ht
      by_cases hb : t ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨⟨ht.1,hb⟩,fun h => ht.2 (Or.inl h)⟩
    calc
      _ ≤ volume (((I \ B) \ C) ∪ B) := measure_mono hsub
      _ ≤ volume ((I \ B) \ C) + volume B := measure_union_le _ _
      _ < ε := by simpa [hBnull] using hvol
end MeasureTheory
