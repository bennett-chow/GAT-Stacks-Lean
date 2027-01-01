/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-! Localization of nonnegative densities by continuous weighted limits. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace MeasureTheory

/-- Continuous weighted limits of nonnegative integrable source densities have
vanishing mass on every separated moving collar outside the limit support. -/
theorem tendsto_collar_integral_zero_of_weighted_integral_limits
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μs : ∀ i, Measure (X i))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, Measurable (e i)) (j : Y → Z)
    (u : ∀ i, X i → ℝ) (hu : ∀ i, Integrable (u i) (μs i))
    (hupos : ∀ i, ∀ᵐ x ∂μs i, 0 ≤ u i x) (f : Y → ℝ)
    (hweighted : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, T (e i x) * u i x ∂μs i)
      atTop (𝓝 (∫ y, T (j y) * f y ∂μ)))
    (p : Z) (ps : ℕ → Z) (hp : Tendsto ps atTop (𝓝 p)) {r a : ℝ} (hra : r < a)
    (hzero : ∀ᵐ y ∂μ, r < dist p (j y) → f y = 0) :
    Tendsto (fun i => ∫ x in {x | a ≤ dist (ps i) (e i x)}, u i x ∂μs i)
      atTop (𝓝 0) := by
  let b := (r + a) / 2
  have hrb : r < b := by dsimp only [b]; linarith
  have hba : b < a := by dsimp only [b]; linarith
  have hd : Disjoint (closedBall p r) (ball p b)ᶜ := by
    apply disjoint_left.mpr
    intro z hz hzc
    exact hzc (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hrb))
  obtain ⟨T, hTzero, hTone, hTrange⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closedBall isOpen_ball.isClosed_compl hd
  have htarget : (∫ y, T (j y) * f y ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with y hy
    change T (j y) * f y = 0
    by_cases hdist : r < dist p (j y)
    · rw [hy hdist, mul_zero]
    · have hm : j y ∈ closedBall p r := by
        rw [mem_closedBall, dist_comm]
        exact le_of_not_gt hdist
      have hz := hTzero hm
      change T (j y) = 0 at hz
      rw [hz, zero_mul]
  have hlim := hweighted T
  rw [htarget] at hlim
  have hpdist : Tendsto (fun i => dist (ps i) p) atTop (𝓝 (0 : ℝ)) := by
    simpa only [dist_self] using hp.dist (tendsto_const_nhds (x := p))
  have hgood : ∀ᶠ i in atTop, dist (ps i) p < a - b :=
    hpdist.eventually (gt_mem_nhds (sub_pos.mpr hba))
  have hbound : ∀ᶠ i in atTop,
      (∫ x in {x | a ≤ dist (ps i) (e i x)}, u i x ∂μs i) ≤
        ∫ x, T (e i x) * u i x ∂μs i := by
    filter_upwards [hgood] with i hi
    have hs : MeasurableSet {x | a ≤ dist (ps i) (e i x)} :=
      measurableSet_le measurable_const
        ((continuous_const.dist continuous_id).measurable.comp (he i))
    have hw : Integrable (fun x => T (e i x) * u i x) (μs i) := by
      have hb : Integrable (fun x => u i x * T (e i x)) (μs i) :=
        (hu i).mul_bdd (T.continuous.measurable.comp (he i)).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (hTrange (e i x)).1]
            exact (hTrange (e i x)).2)
      simpa only [mul_comm] using hb
    rw [← integral_indicator hs]
    apply integral_mono_ae ((hu i).indicator hs) hw
    filter_upwards [hupos i] with x hxpos
    by_cases hx : a ≤ dist (ps i) (e i x)
    · rw [indicator_of_mem (show x ∈ {x | a ≤ dist (ps i) (e i x)} from hx)]
      have htri := dist_triangle (ps i) p (e i x)
      have houter : e i x ∈ (ball p b)ᶜ := by
        rw [mem_compl_iff, mem_ball, dist_comm]
        linarith
      have hone := hTone houter
      change T (e i x) = 1 at hone
      change u i x ≤ T (e i x) * u i x
      rw [hone, one_mul]
    · rw [indicator_of_notMem (show x ∉ {x | a ≤ dist (ps i) (e i x)} from hx)]
      exact mul_nonneg (hTrange (e i x)).1 hxpos
  exact squeeze_zero' (Eventually.of_forall fun i =>
    integral_nonneg_of_ae (ae_restrict_of_ae (hupos i))) hbound hlim
end MeasureTheory
