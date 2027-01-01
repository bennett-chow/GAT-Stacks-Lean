/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Support
import RicciFlow.Geometry.Flow.RicciFlow.NativeSubmeanPeak

/-! # Logarithmic tests at smooth centers and closure submeans -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Local input at a smooth center y. K is the cutoff logarithmic
Hessian power, E the annular error, φ the cutoff logarithm and H
the mixed Hessian of the test w. All densities use one measure. -/
def nativeLogarithmicTest {R : Type*} [MetricSpace R] [MeasurableSpace R]
    (μ : Measure R) (d : ℕ) (c D L : ℝ) (w : R → ℝ) (y : R) : Prop :=
  ContinuousAt w y ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    c * t ^ d ≤ μ.real (Metric.ball y t) ∧
    ∃ K E φ H : R → ℝ,
      (∀ᵐ z ∂μ, 0 ≤ K z ∧ -L ≤ E z ∧ φ z ≤ 0 ∧ 0 ≤ H z ∧
        (z ∈ Metric.ball y t → D ≤ t ^ d * K z)) ∧
      Integrable (fun z => w z * K z) μ ∧ Integrable (fun z => w z * E z) μ ∧
      (∫ z, w z * (K z + E z) ∂μ) = ∫ z, φ z * H z ∂μ

/-- The integral can be on a fixed outer ball around x. The threshold
on t in the logarithmic test can depend on both y and w. -/
def nativeLogarithmicMeanContract : Prop :=
  ∀ {R : Type*} [MetricSpace R] [MeasurableSpace R] [BorelSpace R]
    (S : Set R) (x : R), x ∈ closure S →
    ∀ (μ : Measure R) [IsFiniteMeasure μ] (d : ℕ) (c D L : ℝ),
    0 < c → 0 < D → 0 ≤ L →
    ∀ w : R → ℝ, Integrable w μ → (∀ᵐ z ∂μ, 0 ≤ w z) → ContinuousAt w x →
    (∀ᶠ y in 𝓝[S] x, nativeLogarithmicTest μ d c D L w y) →
    w x ≤ (2 * L / (c * D)) * ∫ z, w z ∂μ

private theorem smooth_log_bound {R : Type*} [MetricSpace R] [MeasurableSpace R]
    [BorelSpace R] {μ : Measure R} [IsFiniteMeasure μ] {d : ℕ} {c D L : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hL : 0 ≤ L)
    {w : R → ℝ} (hw : Integrable w μ) (hw0 : ∀ᵐ z ∂μ, 0 ≤ w z)
    {y : R} (ht : nativeLogarithmicTest μ d c D L w y) :
    w y ≤ (2 * L / (c * D)) * ∫ z, w z ∂μ := by
  have hi := integral_nonneg_of_ae hw0
  by_cases hy : 0 < w y
  case neg => exact (not_lt.mp hy).trans (by positivity)
  obtain ⟨δ, hδ, hg⟩ := Metric.eventually_nhds_iff_ball.mp
    (ht.1.eventually (lt_mem_nhds (show w y / 2 < w y by linarith)))
  obtain ⟨t, ⟨hm, K, E, φ, H, hb, hK, hE, hG⟩, ht0, htδ⟩ :=
    (ht.2.and (Ioo_mem_nhdsGT hδ)).exists
  have hup : (∫ z, w z * K z ∂μ) ≤ L * ∫ z, w z ∂μ := by
    have hsign : (∫ z, φ z * H z ∂μ) ≤ 0 :=
      integral_nonpos_of_ae (hb.mono fun _ h =>
        mul_nonpos_of_nonpos_of_nonneg h.2.2.1 h.2.2.2.1)
    simp_rw [mul_add] at hG
    rw [integral_add hK hE] at hG
    have herr : -L * (∫ z, w z ∂μ) ≤ ∫ z, w z * E z ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hw.const_mul _) hE ?_
      filter_upwards [hb, hw0] with z hz hz0
      change -L * w z ≤ w z * E z
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hz.2.1 hz0
    linarith only [hsign, hG, herr]
  have ha : MeasurableSet (Metric.ball y t) := Metric.isOpen_ball.measurableSet
  have hlow : μ.real (Metric.ball y t) * (w y / 2 * D) ≤ t ^ d * ∫ z, w z * K z ∂μ := by
    rw [← smul_eq_mul, ← integral_indicator_const _ ha, ← integral_const_mul]
    refine integral_mono_ae ((integrable_const _).indicator ha) (hK.const_mul _) ?_
    filter_upwards [hb, hw0] with z hz hz0
    by_cases hzt : z ∈ Metric.ball y t
    · rw [indicator_of_mem hzt, mul_left_comm]
      exact mul_le_mul (hg z (Metric.ball_subset_ball htδ.le hzt)).le
        (hz.2.2.2.2 hzt) hD.le hz0
    · rw [indicator_of_notMem hzt]
      exact mul_nonneg (pow_nonneg ht0.le _) (mul_nonneg hz0 hz.1)
  have hcancel : c * (w y / 2 * D) ≤ L * ∫ z, w z ∂μ := by
    apply le_of_mul_le_mul_left _ (pow_pos ht0 d)
    rw [← mul_assoc, mul_comm (t ^ d)]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans
      (hlow.trans (mul_le_mul_of_nonneg_left hup (pow_nonneg ht0.le d)))
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hD)]
  linarith only [hcancel]

/-- Keep the charge on the same outer ball, evaluate the inner estimate
at each smooth center separately, and finally pass to x. -/
theorem native_logarithmic_mean : nativeLogarithmicMeanContract := by
  intro R _ _ _ S x hx μ _ d c D L hc hD hL w hw hw0 hwx ht
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact le_of_tendsto (hwx.continuousWithinAt (s := S))
    (ht.mono fun _ hy => smooth_log_bound hc hD hL hw hw0 hy)

end DifferentialGeometry.PDE.RicciFlow
end
