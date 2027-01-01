/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Finite separated covers of totally bounded sets

A finite small-radius cover bounds the packing number. A maximal separated
set therefore supplies both finite centers and coverage, with no closedness
assumption on the set being covered.
-/
open Set
open scoped NNReal ENNReal
namespace Metric
variable {X : Type*} [PseudoEMetricSpace X] {A : Set X} {ε : ℝ≥0}

/-- A positive-scale packing number is finite on a totally bounded set. -/
theorem packingNumber_ne_top_of_totallyBounded (hε : 0 < ε) (hA : TotallyBounded A) :
    packingNumber ε A ≠ ⊤ := by
  obtain ⟨C, _, hC, hcover⟩ := exists_finite_isCover_of_totallyBounded
    (ε := (ε / 2 : ℝ≥0)) (by positivity) hA
  have hp := (packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A).trans
    hcover.externalCoveringNumber_le_encard
  have he : 2 * (ε / 2) = ε := by ring
  rw [he] at hp
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hC) hp

/-- A totally bounded set has a finite separated cover with centers in the set. -/
theorem exists_finite_separated_cover_of_totallyBounded
    (hε : 0 < ε) (hA : TotallyBounded A) :
    ∃ C ⊆ A, C.Finite ∧ IsSeparated ε C ∧ IsCover ε A C := by
  have hp := packingNumber_ne_top_of_totallyBounded hε hA
  refine ⟨maximalSeparatedSet ε A, maximalSeparatedSet_subset, ?_,
    isSeparated_maximalSeparatedSet, isCover_maximalSeparatedSet hp⟩
  apply Set.encard_ne_top_iff.mp
  rwa [encard_maximalSeparatedSet hp]

end Metric

/-- Enlarging a metric cover by a strict radius margin gives an open
neighborhood of each closed ball around a covered point. -/
theorem Metric.IsCover.closedBall_subset_biUnion_ball {X : Type*} [PseudoMetricSpace X]
    {A C : Set X} {ε : ℝ≥0} (hcover : Metric.IsCover ε A C)
    {a : X} (ha : a ∈ A) {δ R : ℝ} (hmargin : δ + ε < R) :
    Metric.closedBall a δ ⊆ ⋃ c ∈ C, Metric.ball c R := by
  obtain ⟨c, hc, hac⟩ := hcover ha
  have hd : dist a c ≤ (ε : ℝ) := by
    change edist a c ≤ (ε : ℝ≥0∞) at hac
    rw [edist_nndist] at hac
    exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hac)
  intro x hx
  refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, ?_⟩⟩
  exact ((dist_triangle x a c).trans (add_le_add hx hd)).trans_lt hmargin
