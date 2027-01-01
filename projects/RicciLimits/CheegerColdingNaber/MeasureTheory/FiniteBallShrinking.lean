/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.NullSphereRadius
import Mathlib.MeasureTheory.Measure.Continuity

/-! Shrinking a finite continuity-ball cover while retaining a strict mass bound. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace MeasureTheory

/-- A finite family of positive-radius null-sphere balls can be shrunk to
strictly smaller positive continuity radii without losing a prescribed strict
bound on the uncovered mass of a finite-measure set. -/
theorem exists_shrunk_finite_continuity_balls
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Finite ι] (μ : Measure X) [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞) (z : ι → X) (R : ι → ℝ)
    (hR : ∀ j, 0 < R j) (hnull : ∀ j, μ (sphere (z j) (R j)) = 0)
    {ε : ℝ≥0∞} (hcover : μ (S \ ⋃ j, closedBall (z j) (R j)) < ε) :
    ∃ r : ι → ℝ, (∀ j, 0 < r j ∧ r j < R j ∧ μ (sphere (z j) (r j)) = 0) ∧
      μ (S \ ⋃ j, ball (z j) (r j)) < ε := by
  classical
  have heq (j) : closedBall (z j) (R j) =ᵐ[μ] ball (z j) (R j) := by
    apply ae_eq_set.mpr
    exact ⟨by rw [closedBall_sdiff_ball]; exact hnull j,
      by rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]⟩
  have hu : (⋃ j, closedBall (z j) (R j)) =ᵐ[μ] ⋃ j, ball (z j) (R j) :=
    EventuallyEqSet.countable_iUnion heq
  have hcover' : μ (S \ ⋃ j, ball (z j) (R j)) < ε := by
    rw [← measure_congr (ae_eq_set_sdiff (Filter.EventuallyEq.rfl) hu)]
    exact hcover
  let T (δ : ℝ) := S \ ⋃ j, ball (z j) (R j - δ)
  have ht := tendsto_measure_biInter_gt (a := (0 : ℝ))
    (s := T) (μ := μ)
    (fun _ _ => (hS.diff (MeasurableSet.iUnion
      fun _ => isOpen_ball.measurableSet)).nullMeasurableSet)
    (fun δ δ' _ hδ => sdiff_subset_sdiff_right (iUnion_mono fun j =>
      ball_subset_ball (by linarith)))
    (show ∃ δ > (0 : ℝ), μ (T δ) ≠ ∞ from
      ⟨1, by norm_num, ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)⟩)
  have hinter : (⋂ δ > (0 : ℝ), T δ) = S \ ⋃ j, ball (z j) (R j) := by
    ext x
    constructor
    · intro hx
      have hxT : ∀ δ > (0 : ℝ), x ∈ T δ := by simpa only [mem_iInter] using hx
      refine ⟨(hxT 1 (by norm_num)).1, ?_⟩
      intro hxball
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxball
      change dist x (z j) < R j at hj
      have hd : 0 < (R j - dist x (z j)) / 2 := by linarith
      apply (hxT _ hd).2
      exact mem_iUnion.mpr ⟨j, by change dist x (z j) < R j - _; linarith⟩
    · rintro ⟨hxS, hx⟩
      apply mem_iInter.mpr
      intro δ
      apply mem_iInter.mpr
      intro hδ
      refine ⟨hxS, ?_⟩
      intro hmem
      apply hx
      exact (iUnion_mono fun j => ball_subset_ball (by linarith : R j - δ ≤ R j)) hmem
  rw [hinter] at ht
  have hrad : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < R j := by
    exact eventually_all.mpr fun j => (gt_mem_nhds (hR j)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hmass, hδR, hδ⟩ :=
    ((ht.eventually (gt_mem_nhds hcover')).and (hrad.and self_mem_nhdsWithin)).exists
  choose r hr hnr using fun j =>
    exists_null_sphere_radius μ (z j) (sub_lt_self (R j) hδ)
  refine ⟨r, fun j => ⟨lt_trans (sub_pos.mpr (hδR j)) (hr j).1, (hr j).2, hnr j⟩, ?_⟩
  exact (measure_mono (sdiff_subset_sdiff_right
    (iUnion_mono fun j => ball_subset_ball (hr j).1.le))).trans_lt hmass
end MeasureTheory
