/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.ProperSpace
import RicciFlow.CheegerNaber2015.Laplacian.Topology.MetricSpace.SeparatedCover

/-!
# Packing and overlap from relative measure growth

Disjoint small balls and one positive finite reference-ball mass give packing
bounds after cancellation. No absolute volume lower bound is used. The explicit
measure-growth interface retains a caller-supplied constant; the uniformly locally
doubling specialization supplies a valid scale and its canonical constant.
-/

open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- An explicit relative growth bound controls the size of a separated packing.
The extended-real coefficient may be infinite; finite coefficients give useful bounds. -/
theorem card_le_of_separated_subset_closedBall_of_measure_growth
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y)
    [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]
    {r A : ℝ} (hr : 0 < r) {D : ℝ≥0∞}
    (hgrowth : ∀ x, μ (closedBall x ((A + 1) * r)) ≤ D * μ (closedBall x (r / 3)))
    (p : Y) (s : Finset Y)
    (hsub : ∀ x ∈ s, dist x p ≤ A * r)
    (hsep : (s : Set Y).Pairwise fun x y => r ≤ dist x y) :
    (s.card : ℝ≥0∞) ≤ D ^ 2 := by
  classical
  let m := μ (closedBall p r)
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (measure_ball_pos μ p hr)
    (measure_mono ball_subset_closedBall)).ne'
  have hmfin : m ≠ ⊤ := (isCompact_closedBall p r).measure_lt_top.ne
  have hcompare (x : Y) (hx : x ∈ s) : m ≤ D * μ (closedBall x (r / 3)) := by
    have hcontain : closedBall p r ⊆ closedBall x ((A + 1) * r) := by
      intro y hy
      have hy' : dist y p ≤ r := hy
      have hx' := hsub x hx
      rw [dist_comm x p] at hx'
      exact (dist_triangle y p x).trans (by linarith)
    exact (measure_mono hcontain).trans (hgrowth x)
  have hdisj : (s : Set Y).PairwiseDisjoint (fun x => closedBall x (r / 3)) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hzx hzy
    have hdist := dist_triangle x z y
    have hx' : dist x z ≤ r / 3 := by simpa only [mem_closedBall, dist_comm] using hzx
    have hy' : dist z y ≤ r / 3 := hzy
    have hs := hsep hx hy hxy
    linarith
  have hunion : (⋃ x ∈ s, closedBall x (r / 3)) ⊆ closedBall p ((A + 1) * r) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    have hx' := hsub x hx
    have hy' : dist y x ≤ r / 3 := hyx
    exact (dist_triangle y x p).trans (by linarith)
  have hsum : (s.card : ℝ≥0∞) * m ≤ D ^ 2 * m := by
    calc
      _ = ∑ _x ∈ s, m := by simp
      _ ≤ ∑ x ∈ s, D * μ (closedBall x (r / 3)) := Finset.sum_le_sum hcompare
      _ = D * ∑ x ∈ s, μ (closedBall x (r / 3)) := (Finset.mul_sum ..).symm
      _ = D * μ (⋃ x ∈ s, closedBall x (r / 3)) := by
        rw [measure_biUnion_finset hdisj (fun _ _ => isClosed_closedBall.measurableSet)]
      _ ≤ D * μ (closedBall p ((A + 1) * r)) := mul_le_mul' le_rfl (measure_mono hunion)
      _ ≤ D * (D * m) := by
        apply mul_le_mul' le_rfl
        exact (hgrowth p).trans (mul_le_mul' le_rfl
          (measure_mono (closedBall_subset_closedBall (by linarith))))
      _ = D ^ 2 * m := by rw [pow_two, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_left hm0 hmfin).mp hsum
end MeasureTheory

namespace IsUnifLocDoublingMeasure

/-- A uniformly locally doubling measure gives a uniform packing bound at
sufficiently small scales, for any fixed radius ratio. -/
theorem card_le_of_separated_subset_closedBall
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsUnifLocDoublingMeasure μ]
    [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hrscale : r / 3 ≤ scalingScaleOf μ (3 * (A + 1)))
    (p : Y) (s : Finset Y)
    (hsub : ∀ x ∈ s, dist x p ≤ A * r)
    (hsep : (s : Set Y).Pairwise fun x y => r ≤ dist x y) :
    (s.card : ℝ≥0∞) ≤ (scalingConstantOf μ (3 * (A + 1)) : ℝ≥0∞) ^ 2 := by
  apply MeasureTheory.card_le_of_separated_subset_closedBall_of_measure_growth μ hr
    (fun x => ?_) p s hsub hsep
  have h := measure_mul_le_scalingConstantOf_mul μ (x := x)
    (K := 3 * (A + 1)) (t := 3 * (A + 1)) (r := r / 3)
    ⟨by positivity, le_rfl⟩ hrscale
  have heq : 3 * (A + 1) * (r / 3) = (A + 1) * r := by ring
  rwa [heq] at h
end IsUnifLocDoublingMeasure


namespace MeasureTheory

/-- A compact set has a finite separated cover whose enlarged balls have
bounded multiplicity, with an explicit finite measure-growth coefficient. -/
theorem exists_finset_cover_bounded_overlap_of_measure_growth
    {Y : Type*} [PseudoMetricSpace Y] [ProperSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y)
    [IsOpenPosMeasure μ] [IsFiniteMeasureOnCompacts μ]
    {K : Set Y} (hK : IsCompact K) {r A : ℝ} (hr : 0 < r) {D : ℝ≥0}
    (hgrowth : ∀ x, μ (closedBall x ((A + 1) * r)) ≤ (D : ℝ≥0∞) * μ (closedBall x (r / 3))) :
    ∃ s : Finset Y, (s : Set Y) ⊆ K ∧ IsCover (NNReal.mk r hr.le) K (s : Set Y) ∧
      IsSeparated (ENNReal.ofReal r) (s : Set Y) ∧
      ∀ p : Y, ((s.filter (fun x => dist x p ≤ A * r)).card : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ 2 := by
  classical
  obtain ⟨s, hsK, hssep, hscover⟩ := hK.exists_finset_isSeparated_isCover
    (r := (NNReal.mk r hr.le)) (by intro h; exact hr.ne' (congrArg (fun t : ℝ≥0 => (t : ℝ)) h))
  refine ⟨s, hsK, hscover, ?_, ?_⟩
  · convert hssep using 1
    exact ENNReal.ofReal_eq_coe_nnreal hr.le
  · intro p
    apply card_le_of_separated_subset_closedBall_of_measure_growth μ hr hgrowth p
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h := hssep ((Finset.mem_filter.mp hx).1) ((Finset.mem_filter.mp hy).1) hxy
      have hh : ENNReal.ofReal r < edist x y := by
        simpa only [ENNReal.ofReal_eq_coe_nnreal hr.le] using h
      rw [edist_dist] at hh
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hh).le
end MeasureTheory
