/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakConditioning
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Relative ball growth under weak convergence

Moving centers and positive radius margins allow continuity-ball arguments.
Asymptotic power comparisons then pass to the exact limiting ratio, with the
scale radii fixed before taking the measure-sequence limit. No absolute mass
lower bound, normalization or null-boundary assumption on target balls is needed.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- A relative bound on separated radii passes to closed limit balls under weak
finite-measure convergence and converging centers. -/
theorem FiniteMeasure.closedBall_growth_of_tendsto
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hconv : Tendsto μs atTop (𝓝 μ)) {ps : ℕ → X} {p : X}
    (hp : Tendsto ps atTop (𝓝 p)) {r r' R R' : ℝ} (hr : r' < r) (hR : R < R')
    (C : ℝ≥0)
    (hbound : ∀ᶠ i in atTop, μs i (closedBall (ps i) R') ≤
      C * μs i (closedBall (ps i) r')) :
    μ (closedBall p R) ≤ C * μ (closedBall p r) := by
  let : Nonempty X := ⟨p⟩
  obtain ⟨a, ha, hfa⟩ := exists_null_frontier_thickening (μ : Measure X) {p}
    (by linarith : R < (R + R') / 2)
  obtain ⟨b, hb, hfb⟩ := exists_null_frontier_thickening (μ : Measure X) {p}
    (by linarith : (r + r') / 2 < r)
  simp only [Metric.thickening_singleton] at hfa hfb
  have hconvA := FiniteMeasure.tendsto_apply_of_null_frontier hconv hfa
  have hconvB := FiniteMeasure.tendsto_apply_of_null_frontier hconv hfb
  have hnear : ∀ᶠ i in atTop, dist (ps i) p < min ((R' - R) / 4) ((r - r') / 4) := by
    have hd : Tendsto (fun i => dist (ps i) p) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hp
    exact hd.eventually (Iio_mem_nhds (lt_min (by linarith) (by linarith)))
  have hlocal : ∀ᶠ i in atTop, μs i (ball p a) ≤ C * μs i (ball p b) := by
    filter_upwards [hbound, hnear] with i hi hnear
    have hA : ball p a ⊆ closedBall (ps i) R' := by
      intro x hx
      have hx' : dist x p < a := hx
      have hd := dist_triangle x p (ps i)
      rw [dist_comm p (ps i)] at hd
      change dist x (ps i) ≤ R'
      linarith [ha.2, (lt_min_iff.mp hnear).1]
    have hB : closedBall (ps i) r' ⊆ ball p b := by
      intro x hx
      have hx' : dist x (ps i) ≤ r' := hx
      have hd := dist_triangle x (ps i) p
      change dist x p < b
      linarith [hb.1, (lt_min_iff.mp hnear).2]
    exact ((μs i).apply_mono hA).trans (hi.trans (mul_le_mul_right ((μs i).apply_mono hB) C))
  have hlim : μ (ball p a) ≤ C * μ (ball p b) :=
    le_of_tendsto_of_tendsto hconvA (hconvB.const_mul C) hlocal
  calc
    μ (closedBall p R) ≤ μ (ball p a) := μ.apply_mono (closedBall_subset_ball ha.1)
    _ ≤ C * μ (ball p b) := hlim
    _ ≤ C * μ (closedBall p r) :=
      mul_le_mul_right (μ.apply_mono ((ball_subset_ball hb.2.le).trans ball_subset_closedBall)) C
end MeasureTheory

namespace MeasureTheory

/-- Asymptotic local power comparisons yield the sharp ratio in the weak limit.
The eventual index may depend on the fixed pair of radii and error tolerance. -/
theorem FiniteMeasure.closedBall_power_growth_of_tendsto
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hconv : Tendsto μs atTop (𝓝 μ)) {ps : ℕ → X} {p : X}
    (hp : Tendsto ps atTop (𝓝 p)) (n : ℕ) {S r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hRS : R < S)
    (hbound : ∀ a b : ℝ, 0 < a → a ≤ b → b < S → ∀ η : ℝ, 0 < η →
      ∀ᶠ i in atTop, μs i (closedBall (ps i) b) ≤
        Real.toNNReal ((1 + η) * (b / a) ^ n) * μs i (closedBall (ps i) a)) :
    μ (closedBall p R) ≤ Real.toNNReal ((R / r) ^ n) * μ (closedBall p r) := by
  have hcont : ContinuousAt (fun η : ℝ =>
      Real.toNNReal ((1 + η) * ((R + η) / (r - η)) ^ n)) 0 := by
    apply continuous_real_toNNReal.continuousAt.comp
    apply (continuousAt_const.add continuousAt_id).mul
    apply ContinuousAt.pow
    exact (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub continuousAt_id) (by simpa only [sub_zero] using hr.ne')
  have hlim : Tendsto (fun η : ℝ => Real.toNNReal ((1 + η) *
      ((R + η) / (r - η)) ^ n) * μ (closedBall p r)) (𝓝[>] 0)
      (𝓝 (Real.toNNReal ((R / r) ^ n) * μ (closedBall p r))) := by
    have hh := hcont.tendsto.mul_const (μ (closedBall p r))
    simp only [add_zero, sub_zero, one_mul] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (sub_pos.mpr hRS))] with η hη
  apply FiniteMeasure.closedBall_growth_of_tendsto hconv hp
    (by linarith [hη.1] : r - η < r) (by linarith [hη.1] : R < R + η)
    (Real.toNNReal ((1 + η) * ((R + η) / (r - η)) ^ n))
  exact hbound (r - η) (R + η) (by linarith [hη.2.trans_le (min_le_left _ _)])
    (by linarith [hη.1]) (by linarith [hη.2.trans_le (min_le_right _ _)]) η hη.1
end MeasureTheory
