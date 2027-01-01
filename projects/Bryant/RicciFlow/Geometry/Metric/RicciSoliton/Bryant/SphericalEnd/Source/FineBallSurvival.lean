/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.SupportConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Positive mass in fine moving balls prevents loss in a measured limit -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
namespace BryantBlueprint.SphericalEnd

/-- For weakly convergent probabilities in a common space, a moving point
with persistently positive mass in each fixed-radius ball can be approximated
by points in any carrier of the limiting distribution. -/
theorem exists_near_limit_points_of_fine_ball_mass
    {Y Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace Y]
    (μ : ProbabilityMeasure Y) (e : Y → Z) (he : Measurable e) (ν : ℕ → ProbabilityMeasure Z)
    (hν : Tendsto ν atTop (𝓝 (μ.map e))) (a : ℕ → Z)
    (hball : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, c ≤ (ν n : Measure Z) (ball (a n) r)) :
    ∃ y : ℕ → Y, Tendsto (fun n => dist (a n) (e (y n))) atTop (𝓝 0) := by
  let D := range e
  have hD : D.Nonempty := ⟨e (Classical.choice μ.nonempty), mem_range_self _⟩
  have hnear : Tendsto (fun n => infDist (a n) D) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let G := {z : Z | ε/2 ≤ infDist z D}
    have hG : IsClosed G := isClosed_le continuous_const (continuous_infDist_pt D)
    have hzero : (μ.map e : Measure Z) G = 0 := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply he hG.measurableSet]
      have hempty : e ⁻¹' G = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        change ε/2 ≤ infDist (e y) D at hy
        rw [infDist_zero_of_mem (mem_range_self y)] at hy
        linarith
      rw [hempty, measure_empty]
    obtain ⟨c, hc, hmass⟩ := hball (ε/2) (half_pos hε)
    have hsmall := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hG
    rw [hzero] at hsmall
    filter_upwards [eventually_lt_of_limsup_lt (hsmall.trans_lt hc), hmass] with n hn hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    by_contra! hbad
    have hsub : ball (a n) (ε/2) ⊆ G := by
      intro z hz
      change ε/2 ≤ infDist z D
      have htri := infDist_le_infDist_add_dist (x := a n) (y := z) (s := D)
      rw [dist_comm] at htri
      exact by linarith [mem_ball.mp hz]
    exact (hm.trans (measure_mono hsub)).not_gt hn
  have hex (n : ℕ) : ∃ y : Y,
      dist (a n) (e y) < infDist (a n) D + 1/((n : ℝ)+1) := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (infDist_lt_iff hD).mp
      (lt_add_of_pos_right (infDist (a n) D) (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨y, hy⟩
  choose y hy using hex
  exact ⟨y, squeeze_zero (fun _ => dist_nonneg) (fun n => (hy n).le)
    (by simpa only [add_zero] using hnear.add tendsto_one_div_add_atTop_nhds_zero_nat)⟩

end BryantBlueprint.SphericalEnd
