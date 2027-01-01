/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.NullSphereRadius
import Mathlib.MeasureTheory.Measure.Continuity

/-! Prescribed relative radius control for finite null-sphere shrinking. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace MeasureTheory

/-- Any finite open-ball cover with a strict measure-loss bound can be
shrunk to null-sphere radii above arbitrary prescribed nonnegative lower
thresholds. No null-boundary hypothesis on the original balls is needed. -/
theorem exists_controlled_shrunk_finite_balls
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Finite ι] (μ : Measure X) [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞) (z : ι → X) (L R : ι → ℝ)
    (hL : ∀ j, 0 ≤ L j) (hLR : ∀ j, L j < R j)
    {ε : ℝ≥0∞} (hcover : μ (S \ ⋃ j, ball (z j) (R j)) < ε) :
    ∃ r : ι → ℝ, (∀ j, 0 < r j ∧ L j < r j ∧ r j < R j ∧
      μ (sphere (z j) (r j)) = 0) ∧
      μ (S \ ⋃ j, ball (z j) (r j)) < ε := by
  classical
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
  have hrad : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < R j - L j := by
    exact eventually_all.mpr fun j =>
      (gt_mem_nhds (sub_pos.mpr (hLR j))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hmass, hδR, hδ⟩ :=
    ((ht.eventually (gt_mem_nhds hcover)).and (hrad.and self_mem_nhdsWithin)).exists
  choose r hr hnr using fun j =>
    exists_null_sphere_radius μ (z j) (sub_lt_self (R j) hδ)
  have hlower (j : ι) : L j < r j := by linarith [(hr j).1, hδR j]
  refine ⟨r, fun j => ⟨(hL j).trans_lt (hlower j), hlower j, (hr j).2, hnr j⟩, ?_⟩
  exact (measure_mono (sdiff_subset_sdiff_right
    (iUnion_mono fun j => ball_subset_ball (hr j).1.le))).trans_lt hmass
end MeasureTheory
