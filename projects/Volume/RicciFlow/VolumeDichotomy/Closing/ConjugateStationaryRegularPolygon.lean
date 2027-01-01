/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryShadowNull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # A uniformly short two-segment regular path in the same coordinate ball -/

noncomputable section
open Set Metric MeasureTheory AffineMap
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Cubic spatial tubes produce actual regular polygonal legs in the same
coordinate ball. The bound is Euclidean coordinate length; conversion to the
metric-model length uses the smooth metric on a compact larger ball. -/
theorem exists_two_segment_regular_path_of_cubic_tubes
    (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {C δ : ℝ}
    (hδ : 0 < δ)
    (tube : ∀ r, 0 < r → r < δ → μ (thickening r S) < ⊤ ∧
      μ.real (thickening r S) ≤ C * r ^ 3)
    {c p q : E} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ ball c R) (hq : q ∈ ball c R) (hpS : p ∉ S) (hqS : q ∉ S) :
    ∃ m ∈ ball c R,
      (∀ t ∈ Icc (0 : ℝ) 1, lineMap p m t ∈ ball c R \ S) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, lineMap q m t ∈ ball c R \ S) ∧
      dist p m + dist m q < 4 * R := by
  have zp := segmentShadow_measure_zero_of_cubic_tubes μ hδ S hpS tube
  have zq := segmentShadow_measure_zero_of_cubic_tubes μ hδ S hqS tube
  have zn : μ (segmentShadow p S ∪ segmentShadow q S) = 0 := measure_union_null zp zq
  have positive : μ (ball c R \ (segmentShadow p S ∪ segmentShadow q S)) ≠ 0 := by
    rw [measure_sdiff_null zn]
    exact isOpen_ball.measure_ne_zero μ ⟨c, mem_ball_self hR⟩
  obtain ⟨m, hm⟩ := nonempty_of_measure_ne_zero positive
  refine ⟨m, hm.1, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨(convex_ball c R).lineMap_mem hp hm.1 ht, ?_⟩
    intro hit
    exact hm.2 (Or.inl ⟨t, ht, hit⟩)
  · intro t ht
    refine ⟨(convex_ball c R).lineMap_mem hq hm.1 ht, ?_⟩
    intro hit
    exact hm.2 (Or.inr ⟨t, ht, hit⟩)
  · have pm : dist p m < 2 * R := by
      have cp : dist p c < R := hp
      have cm : dist c m < R := by simpa only [mem_ball, dist_comm] using hm.1
      exact (dist_triangle p c m).trans_lt (by linarith)
    have qm : dist m q < 2 * R := by
      have cq : dist c q < R := by simpa only [mem_ball, dist_comm] using hq
      have cm : dist m c < R := hm.1
      exact (dist_triangle m c q).trans_lt (by linarith)
    linarith

end RicciFlow.VolumeDichotomy.Closing
