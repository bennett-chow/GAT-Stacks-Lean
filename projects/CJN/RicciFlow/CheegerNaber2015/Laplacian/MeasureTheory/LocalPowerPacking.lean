/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MetricPacking

/-! Finite separated-set packing from full-support local power comparison.
The coefficient may depend on the outer radius; no global doubling constant is needed. -/

noncomputable section
namespace MeasureTheory
open Set Filter Metric _root_.MeasureTheory.Measure
open scoped ENNReal NNReal Topology
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Relative ball comparison with a finite outer-radius coefficient bounds
every separated finite subset of a bounded ball. -/
theorem card_le_of_local_power_comparison
    (μ : Measure X) [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ] (d : ℕ) (K : ℝ → ℝ≥0)
    (hcomp : ∀ x : X, ∀ r s : ℝ, 0 < r → r ≤ s →
      μ (closedBall x s) ≤ (K s : ℝ≥0∞) * ENNReal.ofReal ((s / r) ^ d) * μ (closedBall x r))
    (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (S : Finset X) (hsub : ∀ x ∈ S, dist x p ≤ R)
    (hsep : (S : Set X).Pairwise fun x y => r ≤ dist x y) :
    (S.card : ℝ≥0∞) ≤ (K (2 * R) : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((12 * R / r) ^ d) := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  let m := μ (closedBall p R)
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (measure_ball_pos μ p hR)
    (measure_mono ball_subset_closedBall)).ne'
  have hmfin : m ≠ ∞ := (isCompact_closedBall p R).measure_ne_top
  let D := (K (2 * R) : ℝ≥0∞) * ENNReal.ofReal ((6 * R / r) ^ d)
  have hcompare (x : X) (hx : x ∈ S) : m ≤ D * μ (closedBall x (r / 3)) := by
    have hcontain : closedBall p R ⊆ closedBall x (2 * R) := by
      intro y hy
      have hy' : dist y p ≤ R := hy
      have hx' := hsub x hx
      rw [dist_comm x p] at hx'
      exact (dist_triangle y p x).trans (by linarith)
    have hh := hcomp x (r / 3) (2 * R) (by positivity) (by linarith)
    have heq : 2 * R / (r / 3) = 6 * R / r := by ring
    rw [heq] at hh
    exact (measure_mono hcontain).trans hh
  have hdisj : (S : Set X).PairwiseDisjoint (fun x => closedBall x (r / 3)) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hzx hzy
    have hdist := dist_triangle x z y
    have hx' : dist x z ≤ r / 3 := by simpa only [mem_closedBall, dist_comm] using hzx
    have hy' : dist z y ≤ r / 3 := hzy
    have hs := hsep hx hy hxy
    linarith
  have hunion : (⋃ x ∈ S, closedBall x (r / 3)) ⊆ closedBall p (2 * R) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    have hx' := hsub x hx
    have hy' : dist y x ≤ r / 3 := hyx
    exact (dist_triangle y x p).trans (by linarith)
  have hsum : (S.card : ℝ≥0∞) * m ≤
      (D * ((K (2 * R) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ d))) * m := by
    calc
      _ = ∑ _x ∈ S, m := by simp
      _ ≤ ∑ x ∈ S, D * μ (closedBall x (r / 3)) := Finset.sum_le_sum hcompare
      _ = D * ∑ x ∈ S, μ (closedBall x (r / 3)) := (Finset.mul_sum ..).symm
      _ = D * μ (⋃ x ∈ S, closedBall x (r / 3)) := by
        rw [measure_biUnion_finset hdisj (fun _ _ => isClosed_closedBall.measurableSet)]
      _ ≤ D * μ (closedBall p (2 * R)) := mul_le_mul' le_rfl (measure_mono hunion)
      _ ≤ D * (((K (2 * R) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ d)) * m) := by
        apply mul_le_mul' le_rfl
        simpa only [mul_div_cancel_right₀ 2 hR.ne'] using hcomp p R (2 * R) hR (by linarith)
      _ = _ := (mul_assoc _ _ _).symm
  have hc := (ENNReal.mul_le_mul_iff_left hm0 hmfin).mp hsum
  have hbase : ENNReal.ofReal ((6 * R / r) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ d) =
      ENNReal.ofReal ((12 * R / r) ^ d) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2
    ring
  have heq : D * ((K (2 * R) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ d)) =
      (K (2 * R) : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((12 * R / r) ^ d) := by
    dsimp [D]
    calc
      _ = (K (2 * R) : ℝ≥0∞) ^ 2 *
          (ENNReal.ofReal ((6 * R / r) ^ d) * ENNReal.ofReal ((2 : ℝ) ^ d)) := by ring
      _ = _ := by rw [hbase]
  rwa [heq] at hc
end MeasureTheory
