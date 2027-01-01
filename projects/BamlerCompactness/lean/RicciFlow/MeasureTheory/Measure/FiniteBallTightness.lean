/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Tightness from uniform finite ball covers

In a complete metric space, finite ball covers at every radius, losing
arbitrarily little mass uniformly over a family, imply tightness. The proof
intersects finite unions of closed balls and sums geometric mass losses.
-/

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- Uniform approximation by finite unions of arbitrarily small closed balls
implies tightness. No properness or local compactness is assumed. -/
theorem isTightMeasureSet_of_finite_closedBall_covers
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    {S : Set (Measure X)}
    (hcover : ∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ t : Finset X, ∀ μ ∈ S, μ (⋃ x ∈ t, Metric.closedBall x r)ᶜ ≤ ε) :
    IsTightMeasureSet S := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨u, _, hu_pos, hu⟩ : ∃ u : ℕ → ℝ, StrictAnti u ∧
      (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) : ∃ t : Finset X, ∀ μ ∈ S,
      μ (⋃ x ∈ t, Metric.closedBall x (u n))ᶜ ≤ ε * 2 ^ (-(n + 1) : ℤ) :=
    hcover (u n) (hu_pos n) _ (ENNReal.mul_pos_iff.mpr ⟨hε,
      ENNReal.zpow_pos (by simp) (by simp) _⟩)
  choose t ht using hex
  let K := ⋂ n, ⋃ x ∈ t n, Metric.closedBall x (u n)
  have hKclosed : IsClosed K := by
    apply isClosed_iInter
    intro n
    exact (t n).finite_toSet.isClosed_biUnion (fun _ _ => Metric.isClosed_closedBall)
  have hKbounded : TotallyBounded K := by
    apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds hδ)).exists
    refine ⟨(t n : Set X), (t n).finite_toSet, ?_⟩
    calc
      K ⊆ ⋃ x ∈ t n, Metric.closedBall x (u n) := iInter_subset _ n
      _ ⊆ ⋃ x ∈ (t n : Set X), Metric.ball x δ := by
        exact iUnion₂_mono fun _ _ => Metric.closedBall_subset_ball hn
  refine ⟨K, hKbounded.isCompact_of_isClosed hKclosed, ?_⟩
  intro μ hμ
  calc
    μ Kᶜ = μ (⋃ n, (⋃ x ∈ t n, Metric.closedBall x (u n))ᶜ) := by simp [K]
    _ ≤ ∑' n, μ (⋃ x ∈ t n, Metric.closedBall x (u n))ᶜ := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ε * 2 ^ (-(n + 1) : ℤ) := ENNReal.tsum_le_tsum (fun n => ht n μ hμ)
    _ = ε := by
      rw [ENNReal.tsum_mul_left]
      have hs : (∑' n : ℕ, (2 : ℝ≥0∞) ^ (-(n + 1) : ℤ)) = 1 := by
        ring_nf
        exact ENNReal.tsum_two_zpow_neg_add_one
      rw [hs, mul_one]

end MeasureTheory
