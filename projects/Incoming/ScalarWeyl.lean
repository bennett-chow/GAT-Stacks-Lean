/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarMollify
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # A local smooth representative of an integrable weak solution

A compactly supported normalized radial kernel converges at almost every
center by differentiation of integrals. Weak harmonicity turns the limit
into an exact fixed-scale formula throughout a smaller ball.
-/

open Set Metric Filter MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology Convolution

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ → ℝ}

theorem scalarRadial_support (hz : ∀ s : ℝ, 1 ≤ s → a s = 0)
    {r : ℝ} (hr : 0 < r) (x : E) :
    Function.support (scalarRadial a r x) ⊆ closedBall x r := by
  intro y hy
  by_contra hn
  have hh : r < ‖y - x‖ := by
    simpa only [mem_closedBall, dist_eq_norm, not_le] using hn
  have hle : 1 ≤ ‖y - x‖ ^ 2 / r ^ 2 :=
    (one_le_div (pow_pos hr _)).mpr (pow_le_pow_left₀ hr.le hh.le _)
  exact hy (by rw [scalarRadial, hz _ hle, zero_div])

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- An explicit smooth profile normalized for the actual model Haar measure. -/
theorem scalarRadial_profile (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ (a : ℝ → ℝ) (B : ℝ), ContDiff ℝ ∞ a ∧ (∀ s : ℝ, 1 ≤ s → a s = 0) ∧
      (∀ s : ℝ, |a s| ≤ B) ∧ (∫ z : E, a (‖z‖ ^ 2) ∂μ) = 1 := by
  let b := fun s : ℝ => Real.smoothTransition (1 - s)
  have hb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hz (s : ℝ) (hs : 1 ≤ s) : b s = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  let f := fun z : E => b (‖z‖ ^ 2)
  have hf : Continuous f := hb.continuous.comp (continuous_id.norm.pow 2)
  have hk : HasCompactSupport f := by
    have he : f = scalarRadial b 1 (0 : E) := by
      funext z
      simp [scalarRadial, f]
    rw [he]
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (scalarRadial_support hz zero_lt_one _)
  let c := ∫ z, f z ∂μ
  have hc : 0 < c := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hk
    (fun z => Real.smoothTransition.nonneg _) (x := 0) (by simp [f, b])
  refine ⟨fun s => b s / c, 1 / c, hb.div_const _, ?_, ?_, ?_⟩
  · intro s hs
    change b s / c = 0
    rw [hz s hs, zero_div]
  · intro s
    rw [abs_div, abs_of_pos hc, abs_of_nonneg (show 0 ≤ b s from Real.smoothTransition.nonneg _)]
    exact div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) hc.le
  · rw [integral_div]
    exact div_self hc.ne'

theorem scalarRadial_integral (hn : (∫ z : E, a (‖z‖ ^ 2) ∂μ) = 1)
    {r : ℝ} (hr : 0 < r) (x : E) :
    (∫ y, scalarRadial a r x y ∂μ) = 1 := by
  let f := fun z : E => a (‖z‖ ^ 2)
  have he (z : E) : a (‖z‖ ^ 2 / r ^ 2) = f (r⁻¹ • z) := by
    unfold f
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow, inv_pow,
      mul_comm, div_eq_mul_inv]
  unfold scalarRadial
  simp_rw [he]
  rw [integral_div, integral_sub_right_eq_self (fun z => f (r⁻¹ • z)) x,
    integral_comp_inv_smul_of_nonneg μ f hr.le, smul_eq_mul]
  change r ^ Module.finrank ℝ E * (∫ z : E, a (‖z‖ ^ 2) ∂μ) / _ = _
  rw [hn, mul_one, div_self (pow_ne_zero _ hr.ne')]

/-- Lebesgue differentiation for the radial kernels, independent of the
weak equation. It will be applied after extension from K by zero. -/
theorem scalarRadial_ae_limit (hz : ∀ s : ℝ, 1 ≤ s → a s = 0)
    {B : ℝ} (hB : ∀ s : ℝ, |a s| ≤ B) (hn : (∫ z : E, a (‖z‖ ^ 2) ∂μ) = 1)
    {w : E → ℝ} (hw : Integrable w μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ∫ y, w y * scalarRadial a r x y ∂μ)
      (𝓝[>] 0) (𝓝 (w x)) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub
    hw.locallyIntegrable] with x hx
  have hvol : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have h := hx.comp (Besicovitch.tendsto_filterAt μ x)
  simp_rw [mul_comm (w _), ← smul_eq_mul]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub
    (B * μ.real (ball (0 : E) 1)) h
  · exact Eventually.of_forall fun _ => hw.integrableOn
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (scalarRadial_integral hn (show 0 < r from hr) x).symm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact scalarRadial_support hz (show 0 < r from hr) x
  · filter_upwards [self_mem_nhdsWithin] with r hr y
    have hr' : 0 < r := hr
    rw [scalarRadial, abs_div, abs_of_pos (pow_pos hr' _), addHaar_real_closedBall μ x hr'.le,
      mul_div_mul_right _ _ hvol.ne']
    exact div_le_div_of_nonneg_right (hB _) (pow_pos hr' _).le

variable {K : Set E} {w : E → ℝ}

omit [μ.IsAddHaarMeasure] in
/-- At a fixed positive scale the compact integral is a smooth convolution. -/
theorem scalarMollify_smooth (hK : MeasurableSet K) (hw : IntegrableOn w K μ)
    (ha : ContDiff ℝ ∞ a) (hz : ∀ s : ℝ, 1 ≤ s → a s = 0) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x : E => ∫ y in K, w y * scalarRadial a r x y ∂μ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let g := scalarRadial a r (0 : E)
  have hgc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (scalarRadial_support hz hr _)
  have hg : ContDiff ℝ ∞ g := by
    have hc : ContDiff ℝ ∞ (fun y : E => ‖y - 0‖ ^ 2 / r ^ 2) :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _
    exact (ha.comp hc).div_const _
  have he : (fun x : E => ∫ y in K, w y * scalarRadial a r x y ∂μ) =
      (K.indicator w ⋆[L, μ] g) := by
    funext x
    rw [convolution_def, ← integral_indicator hK]
    apply integral_congr_ae
    filter_upwards with y
    change K.indicator (fun z => w z * scalarRadial a r x z) y = K.indicator w y * g (x - y)
    rw [indicator_mul_left]
    simp only [g, scalarRadial, sub_zero, norm_sub_rev x y]
  rw [he]
  exact hgc.contDiff_convolution_right (n := ⊤) L
    (hw.integrable_indicator hK).locallyIntegrable hg

/-- Local Weyl lemma. The witness is globally smooth in the coordinates
and represents w almost everywhere on the smaller ball. No boundary values
or smoothness of w are required. -/
theorem scalarWeakLaplace.smooth_representative (hweak : scalarWeakLaplace μ K w)
    (hK : IsCompact K) (hw : IntegrableOn w K μ) {x₀ : E} {R : ℝ}
    (hR : 0 < R) (hball : ball x₀ (2 * R) ⊆ K) :
    ∃ q : E → ℝ, ContDiff ℝ ∞ q ∧ q =ᵐ[μ.restrict (ball x₀ R)] w := by
  obtain ⟨a, B, ha, hz, hB, hn⟩ := scalarRadial_profile μ
  obtain ⟨s, hs, hsR⟩ := exists_between hR
  refine ⟨_, scalarMollify_smooth hK.measurableSet hw ha hz hs, ?_⟩
  have hlim := scalarRadial_ae_limit hz hB hn (hw.integrable_indicator hK.measurableSet)
  filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem measurableSet_ball] with x hl hx
  have hxK : x ∈ K := hball (ball_subset_ball (by linarith only [hR] : R ≤ 2 * R) hx)
  rw [indicator_of_mem hxK] at hl
  apply tendsto_nhds_unique _ hl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  rw [scalarMollify_eq hK hw hweak ha hz hball hx ⟨hs, hsR⟩ hr,
    ← integral_indicator hK.measurableSet]
  simp only [indicator_mul_left]

end MMPCheck
