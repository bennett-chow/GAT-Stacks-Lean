/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! Canonical finite separated nets on totally bounded sets. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- A totally bounded set has a finite internal net whose distinct points are
farther apart than the prescribed positive scale. This uses the canonical
maximal separated set, after deriving finiteness of its packing number. -/
theorem TotallyBounded.exists_finite_separated_cover
    {Z : Type*} [PseudoMetricSpace Z] {S : Set Z} (hS : TotallyBounded S)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ N : Set Z, N ⊆ S ∧ N.Finite ∧ IsSeparated ε N ∧ IsCover ε S N := by
  have hhalf : ε / 2 ≠ 0 := by positivity
  obtain ⟨C, _, hCfinite, hcover⟩ := exists_finite_isCover_of_totallyBounded hhalf hS
  have hp : packingNumber ε S ≠ ⊤ := by
    have hpbound := (packingNumber_two_mul_le_externalCoveringNumber (ε / 2) S).trans
      hcover.externalCoveringNumber_le_encard
    have heq : 2 * (ε / 2) = ε := by ring
    rw [heq] at hpbound
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hCfinite) hpbound
  have hnfin : (maximalSeparatedSet ε S).Finite :=
    Set.encard_ne_top_iff.mp (by rwa [encard_maximalSeparatedSet hp])
  exact ⟨maximalSeparatedSet ε S, maximalSeparatedSet_subset, hnfin,
    isSeparated_maximalSeparatedSet, isCover_maximalSeparatedSet hp⟩
