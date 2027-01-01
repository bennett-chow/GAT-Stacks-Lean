/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! Internal separated nets and their elementary covering consequences.

The first proof generalizes the selected CN2015 compact-net construction to
arbitrary totally bounded sets, preserving centers inside a possibly nonclosed set.
The disjointness conclusion uses actual separation, not minimal dense cardinality.
-/

open Set Metric
open scoped NNReal ENNReal

/-- A totally bounded set admits a finite internal separated net without closedness. -/
theorem TotallyBounded.exists_finset_isSeparated_isCover
    {X : Type*} [PseudoEMetricSpace X] {S : Set X} (hS : TotallyBounded S)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ s : Finset X, (s : Set X) ⊆ S ∧ IsSeparated ε (s : Set X) ∧
      IsCover ε S (s : Set X) := by
  classical
  obtain ⟨T, _, hTfin, hTcover⟩ := exists_finite_isCover_of_totallyBounded
    (ε := ε / 2) (div_ne_zero hε (by norm_num)) hS
  have hpack : packingNumber ε S ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hTfin)
    have hh := (packingNumber_two_mul_le_externalCoveringNumber (ε / 2) S).trans
      hTcover.externalCoveringNumber_le_encard
    have hrad : (2 : ℝ≥0) * (ε / 2) = ε := by ring
    simpa only [hrad] using hh
  have hfin : (maximalSeparatedSet ε S).Finite := by
    apply Set.encard_ne_top_iff.mp
    rwa [encard_maximalSeparatedSet hpack]
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · simpa using (maximalSeparatedSet_subset (ε := ε) (A := S))
  · simpa using (isSeparated_maximalSeparatedSet (ε := ε) (A := S))
  · simpa using isCover_maximalSeparatedSet hpack

namespace Metric
variable {X : Type*} [PseudoMetricSpace X] {S N : Set X} {ε : ℝ≥0} {r : ℝ}

/-- Separation implies disjoint small open balls; no minimality assertion is used. -/
theorem IsSeparated.pairwiseDisjoint_ball_of_two_mul_le (hS : IsSeparated ε S)
    (hr : 2 * r ≤ (ε : ℝ)) : S.PairwiseDisjoint (fun x => ball x r) := by
  intro x hx y hy hxy
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  have hsep : (ε : ℝ) < dist x y := by
    have hh := hS hx hy hxy
    change (ε : ℝ≥0∞) < edist x y at hh
    rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg] at hh
  have hxz : dist x z < r := by simpa only [mem_ball, dist_comm] using hzx
  have hzy' : dist z y < r := hzy
  have ht := dist_triangle x z y
  linarith

/-- A closed-radius cover of a set covers its open thickening by larger open balls. -/
theorem IsCover.thickening_subset_iUnion_ball (hN : IsCover ε S N) :
    thickening r S ⊆ ⋃ y ∈ N, ball y (r + ε) := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp hx
  obtain ⟨y, hy, hzy⟩ := hN hz
  have hzy' : dist z y ≤ (ε : ℝ) := by
    change edist z y ≤ (ε : ℝ≥0∞) at hzy
    rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg] at hzy
  simp only [mem_iUnion, exists_prop, mem_ball]
  exact ⟨y, hy, (dist_triangle x z y).trans_lt (add_lt_add_of_lt_of_le hxz hzy')⟩
end Metric
