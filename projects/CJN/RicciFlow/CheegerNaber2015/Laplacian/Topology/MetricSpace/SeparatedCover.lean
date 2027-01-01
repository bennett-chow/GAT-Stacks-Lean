/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! Finite separated nets in compact pseudoemetric spaces, using canonical
Mathlib packing numbers and covers. -/

open Set Metric
open scoped NNReal ENNReal

/-- A compact set admits a finite separated net at every positive scale. -/
theorem IsCompact.exists_finset_isSeparated_isCover
    {Y : Type*} [PseudoEMetricSpace Y] {K : Set Y} (hK : IsCompact K)
    {r : ℝ≥0} (hr : r ≠ 0) :
    ∃ s : Finset Y, (s : Set Y) ⊆ K ∧ IsSeparated r (s : Set Y) ∧
      IsCover r K (s : Set Y) := by
  classical
  obtain ⟨T, _, hTfin, hTcover⟩ := exists_finite_isCover_of_isCompact
    (ε := r / 2) (div_ne_zero hr (by norm_num)) hK
  have hpack : packingNumber r K ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hTfin)
    have hh := (packingNumber_two_mul_le_externalCoveringNumber (r / 2) K).trans
      hTcover.externalCoveringNumber_le_encard
    have hrad : (2 : ℝ≥0) * (r / 2) = r := by ring
    simpa only [hrad] using hh
  have hfin : (maximalSeparatedSet r K).Finite := by
    apply Set.encard_ne_top_iff.mp
    rwa [encard_maximalSeparatedSet hpack]
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · simpa using (maximalSeparatedSet_subset (ε := r) (A := K))
  · simpa using (isSeparated_maximalSeparatedSet (ε := r) (A := K))
  · simpa using isCover_maximalSeparatedSet hpack
