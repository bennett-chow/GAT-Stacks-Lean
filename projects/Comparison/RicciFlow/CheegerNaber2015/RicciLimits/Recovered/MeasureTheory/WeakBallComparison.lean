/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakBallGrowth

/-!
# Continuous-profile ball comparison in weak limits

Positive radius margins are removed only after passing to the weak limit.
The resulting sharp comparison also rules out positive-radius sphere mass.
No absolute noncollapse or null-sphere assumption is required.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory

/-- A continuous model-volume ratio passes to weak limits with moving centers.
The source comparison is only needed eventually for each fixed pair of radii. -/
theorem FiniteMeasure.closedBall_ratio_of_tendsto
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hconv : Tendsto μs atTop (𝓝 μ)) {ps : ℕ → X} {p : X}
    (hp : Tendsto ps atTop (𝓝 p)) (V : ℝ → ℝ) {S r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hRS : R < S)
    (hVr : ContinuousAt V r) (hVR : ContinuousAt V R) (hV0 : V r ≠ 0)
    (hbound : ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      ∀ᶠ i in atTop, μs i (closedBall (ps i) b) ≤
        Real.toNNReal (V b / V a) * μs i (closedBall (ps i) a)) :
    μ (closedBall p R) ≤ Real.toNNReal (V R / V r) * μ (closedBall p r) := by
  have hc : ContinuousAt (fun η : ℝ => Real.toNNReal (V (R + η) / V (r - η))) 0 := by
    apply continuous_real_toNNReal.continuousAt.comp
    apply ContinuousAt.div
    · have hVR' : ContinuousAt V (R + 0) := by simpa using hVR
      exact hVR'.comp (continuousAt_const.add continuousAt_id)
    · have hVr' : ContinuousAt V (r - 0) := by simpa using hVr
      exact hVr'.comp (continuousAt_const.sub continuousAt_id)
    · simpa using hV0
  have ht := (hc.tendsto.mul_const (μ (closedBall p r))).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simp only [add_zero, sub_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr (sub_pos.mpr hRS))] with η hη
  apply FiniteMeasure.closedBall_growth_of_tendsto hconv hp
    (by linarith [hη.1] : r - η < r) (by linarith [hη.1] : R < R + η)
  exact hbound (r - η) (R + η) (by linarith [hη.2.trans_le (min_le_left _ _)])
    (by linarith [hη.1]) (by linarith [hη.2.trans_le (min_le_right _ _)])

/-- A sharp continuous-profile comparison forces equality of closed and open
ball masses at a positive radius. It suffices to compare with smaller balls. -/
theorem FiniteMeasure.closedBall_eq_ball_of_ratio_bound
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : FiniteMeasure X) (p : X) (V : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hV : ContinuousAt V R) (hV0 : V R ≠ 0)
    (hbound : ∀ r : ℝ, 0 < r → r < R →
      μ (closedBall p R) ≤ Real.toNNReal (V R / V r) * μ (closedBall p r)) :
    μ (closedBall p R) = μ (ball p R) := by
  apply le_antisymm ?_ (μ.apply_mono ball_subset_closedBall)
  have hc : ContinuousAt (fun r => Real.toNNReal (V R / V r)) R :=
    continuous_real_toNNReal.continuousAt.comp (continuousAt_const.div hV hV0)
  have ht := (hc.tendsto.mul_const (μ (ball p R))).mono_left
    (show 𝓝[<] R ≤ 𝓝 R from nhdsWithin_le_nhds)
  rw [div_self hV0, Real.toNNReal_one, one_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact (hbound r hr.1 hr.2).trans
    (mul_le_mul_right (μ.apply_mono (closedBall_subset_ball hr.2)) _)

/-- Under the same sharp ratio comparison every such positive-radius sphere
has zero measure. This is a conclusion, not a Portmanteau hypothesis. -/
theorem FiniteMeasure.sphere_null_of_ratio_bound
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : FiniteMeasure X) (p : X) (V : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hV : ContinuousAt V R) (hV0 : V R ≠ 0)
    (hbound : ∀ r : ℝ, 0 < r → r < R →
      μ (closedBall p R) ≤ Real.toNNReal (V R / V r) * μ (closedBall p r)) :
    (μ : Measure X) (sphere p R) = 0 := by
  have heq := μ.closedBall_eq_ball_of_ratio_bound p V hR hV hV0 hbound
  have heq' : (μ : Measure X) (closedBall p R) = (μ : Measure X) (ball p R) := by
    simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) heq
  rw [← closedBall_sdiff_ball, measure_sdiff ball_subset_closedBall
    measurableSet_ball.nullMeasurableSet (measure_ne_top _ _), heq', tsub_self]

end MeasureTheory
