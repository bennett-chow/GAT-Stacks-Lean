/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# Product boxes with null boundary

Lebesgue measure has no atoms at the interval endpoints. A suitable transverse
radius can be chosen while preserving positive finite measure, even under collapse.
-/

open Set MeasureTheory Metric
open scoped ENNReal
namespace MeasureTheory

/-- A product of an open interval and a transverse continuity set has null frontier. -/
theorem measure_frontier_Ioo_prod_eq_zero
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {S : Set Y} (hS : ν (frontier S) = 0)
    {a b : ℝ} (hab : a < b) :
    (volume.prod ν) (frontier (Ioo a b ×ˢ S)) = 0 := by
  rw [frontier_prod_eq]
  apply measure_union_null
  · rw [Measure.prod_prod, hS, mul_zero]
  · rw [Measure.prod_prod, frontier_Ioo hab]
    rw [(Set.toFinite ({a, b} : Set ℝ)).measure_zero volume, zero_mul]

/-- Between a positive-mass inner ball and a finite-mass outer ball there is a
transverse radius yielding positive finite product boxes with null frontier. -/
theorem exists_product_box_null_frontier
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (p : Y) {a b : ℝ} (hab : a < b)
    (hpos : ν (ball p a) ≠ 0) (hfin : ν (ball p b) ≠ ⊤)
    (u v : ℝ) (huv : u < v) :
    ∃ r ∈ Ioo a b, ν (ball p r) ≠ 0 ∧ ν (ball p r) ≠ ⊤ ∧
      (volume.prod ν) (frontier (Ioo u v ×ˢ ball p r)) = 0 := by
  obtain ⟨r, hr, hfront⟩ := exists_null_frontier_thickening ν {p} hab
  simp only [Metric.thickening_singleton] at hfront
  refine ⟨r, hr, ?_, ?_, measure_frontier_Ioo_prod_eq_zero ν hfront huv⟩
  · exact ne_of_gt ((pos_iff_ne_zero.mpr hpos).trans_le
      (measure_mono (ball_subset_ball hr.1.le)))
  · exact ne_top_of_le_ne_top hfin (measure_mono (ball_subset_ball hr.2.le))
end MeasureTheory
