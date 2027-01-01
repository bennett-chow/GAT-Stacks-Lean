/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.SmoothPositivePart
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Smooth approximations of the truncated linear radial profile

These proofs are factored from the existing Euclidean regularized-energy module.
The derivative limit includes the corner and applies to arbitrary measures;
no measure-zero level-set assumption is imposed.
-/
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Real

/-- The shifted smooth positive part approximating `(1 - 2 * t)₊`. -/
def smoothTruncatedLinear (ε t : ℝ) :=
  2 * Real.smoothPositivePart ε (1 / 2 - ε - t)

theorem contDiff_smoothTruncatedLinear (ε : ℝ) :
    ContDiff ℝ ∞ (smoothTruncatedLinear ε) :=
  contDiff_const.mul ((Real.contDiff_smoothPositivePart ε).comp
    (contDiff_const.sub contDiff_id))

theorem hasDerivAt_smoothTruncatedLinear (ε t : ℝ) :
    HasDerivAt (smoothTruncatedLinear ε)
      (-2 * Real.smoothTransition ((1 / 2 - ε - t) / ε)) t := by
  have h := ((Real.hasDerivAt_smoothPositivePart ε (1 / 2 - ε - t)).comp t
    ((hasDerivAt_const t (1 / 2 - ε)).sub (hasDerivAt_id t))).const_mul 2
  change HasDerivAt (smoothTruncatedLinear ε) _ t at h
  apply h.congr_deriv
  ring

theorem deriv_smoothTruncatedLinear (ε t : ℝ) :
    deriv (smoothTruncatedLinear ε) t = -2 * Real.smoothTransition ((1 / 2 - ε - t) / ε) :=
  (hasDerivAt_smoothTruncatedLinear ε t).deriv

theorem smoothTruncatedLinear_support {ε : ℝ} (hε : 0 < ε) :
    tsupport (smoothTruncatedLinear ε) ⊆ Iic (1 / 2 - ε) := by
  apply closure_minimal _ isClosed_Iic
  intro t ht
  change t ≤ 1 / 2 - ε
  apply le_of_not_gt
  intro hh
  apply ht
  rw [smoothTruncatedLinear, Real.smoothPositivePart_of_nonpos hε (by linarith), mul_zero]

theorem smoothTruncatedLinear_support_lt {ε : ℝ} (hε : 0 < ε) :
    tsupport (smoothTruncatedLinear ε) ⊆ Iio (1 / 2 : ℝ) := by
  intro t ht
  have hh := smoothTruncatedLinear_support hε ht
  change t ≤ 1 / 2 - ε at hh
  change t < 1 / 2
  linarith

theorem smoothTruncatedLinear_nonneg {ε t : ℝ} (hε : 0 < ε) :
    0 ≤ smoothTruncatedLinear ε t :=
  mul_nonneg (by norm_num) (Real.smoothPositivePart_nonneg hε)

theorem smoothTruncatedLinear_le {ε t : ℝ} (hε : 0 < ε) :
    smoothTruncatedLinear ε t ≤ max (1 - 2 * t) 0 := by
  rcases le_total (1 / 2 - ε - t) 0 with ht | ht
  · rw [smoothTruncatedLinear, Real.smoothPositivePart_of_nonpos hε ht, mul_zero]
    exact le_max_right _ _
  have hh := Real.smoothPositivePart_le_max (t := 1 / 2 - ε - t) hε
  rw [max_eq_left ht] at hh
  have hm := le_max_left (1 - 2 * t) 0
  unfold smoothTruncatedLinear
  linarith

theorem smoothTruncatedLinear_sub_le {ε t : ℝ} (hε : 0 < ε) :
    max (1 - 2 * t) 0 - 4 * ε ≤ smoothTruncatedLinear ε t := by
  have hh := Real.max_sub_le_smoothPositivePart (t := 1 / 2 - ε - t) hε
  have hm := le_max_left (1 / 2 - ε - t) 0
  have hn := smoothTruncatedLinear_nonneg (t := t) hε
  rw [sub_le_iff_le_add, max_le_iff]
  unfold smoothTruncatedLinear at hn ⊢
  constructor <;> linarith

theorem abs_smoothTruncatedLinear_sub_le {ε t : ℝ} (hε : 0 < ε) :
    |smoothTruncatedLinear ε t - max (1 - 2 * t) 0| ≤ 4 * ε := by
  rw [abs_of_nonpos (sub_nonpos.mpr (smoothTruncatedLinear_le hε))]
  linarith [smoothTruncatedLinear_sub_le (t := t) hε]

theorem deriv_smoothTruncatedLinear_nonpos (ε t : ℝ) :
    deriv (smoothTruncatedLinear ε) t ≤ 0 := by
  rw [deriv_smoothTruncatedLinear]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.smoothTransition.nonneg _)

theorem norm_deriv_smoothTruncatedLinear_le (ε t : ℝ) :
    ‖deriv (smoothTruncatedLinear ε) t‖ ≤ 2 := by
  rw [deriv_smoothTruncatedLinear, norm_mul,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  norm_num
  exact Real.smoothTransition.le_one _


theorem tendsto_smoothTruncatedLinear {ε : ℕ → ℝ}
    (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun j => smoothTruncatedLinear (ε j) t) atTop (𝓝 (max (1 - 2 * t) 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun j => by
      simpa only [Real.norm_eq_abs] using abs_smoothTruncatedLinear_sub_le (t := t) (hε j))
  simpa using hlim.const_mul 4

theorem tendsto_deriv_smoothTruncatedLinear {ε : ℕ → ℝ}
    (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun j => deriv (smoothTruncatedLinear (ε j)) t) atTop
      (𝓝 (if t < 1 / 2 then -2 else 0)) := by
  by_cases ht : t < 1 / 2
  · simp only [ite_eq_left ht]
    have he : ∀ᶠ j in atTop, ε j < (1 / 2 - t) / 2 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with j hj
    rw [deriv_smoothTruncatedLinear, Real.smoothTransition.one_of_one_le]
    · simp
    · apply (le_div_iff₀ (hε j)).mpr
      linarith
  · simp only [ite_eq_right ht]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun j => by
      change 0 = deriv (smoothTruncatedLinear (ε j)) t
      rw [deriv_smoothTruncatedLinear, Real.smoothTransition.zero_of_nonpos, mul_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hε j]) (hε j).le


theorem tendsto_integral_smoothTruncatedLinear {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {e q : α → ℝ} (he : Integrable e μ)
    (hq : AEStronglyMeasurable q μ) (hq₀ : ∀ᵐ x ∂μ, 0 ≤ q x)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, e x * smoothTruncatedLinear (ε j) (q x) ∂μ) atTop
      (𝓝 (∫ x, e x * max (1 - 2 * q x) 0 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖e x‖)
    (fun j => he.aestronglyMeasurable.mul
      ((contDiff_smoothTruncatedLinear (ε j)).continuous.comp_aestronglyMeasurable hq)) he.norm
  · intro j
    filter_upwards [hq₀] with x hx
    simp only [Pi.mul_apply]
    rw [norm_mul, Real.norm_of_nonneg (smoothTruncatedLinear_nonneg (hε j))]
    have hb : smoothTruncatedLinear (ε j) (q x) ≤ 1 :=
      (smoothTruncatedLinear_le (hε j)).trans (max_le (by linarith) (by norm_num))
    exact mul_le_of_le_one_right (norm_nonneg _) hb
  · exact Eventually.of_forall fun x =>
      tendsto_const_nhds.mul (tendsto_smoothTruncatedLinear hε hlim (q x))

theorem tendsto_integral_deriv_smoothTruncatedLinear {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {e q : α → ℝ} (he : Integrable e μ)
    (hq : AEStronglyMeasurable q μ)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, e x * deriv (smoothTruncatedLinear (ε j)) (q x) ∂μ) atTop
      (𝓝 (∫ x, e x * (if q x < 1 / 2 then -2 else 0) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖e x‖ * 2)
    (fun j => he.aestronglyMeasurable.mul <|
      ((contDiff_smoothTruncatedLinear (ε j)).continuous_deriv (by simp)).comp_aestronglyMeasurable
        hq)
    (he.norm.mul_const 2)
  · intro j
    exact Eventually.of_forall fun x => by
      simp only [Pi.mul_apply]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_deriv_smoothTruncatedLinear_le _ _) (norm_nonneg _)
  · exact Eventually.of_forall fun x =>
      tendsto_const_nhds.mul (tendsto_deriv_smoothTruncatedLinear hε hlim (q x))

theorem smoothTruncatedLinear_of_half_le {ε t : ℝ} (hε : 0 < ε)
    (ht : 1 / 2 ≤ t) : smoothTruncatedLinear ε t = 0 := by
  rw [smoothTruncatedLinear, smoothPositivePart_of_nonpos hε (by linarith), mul_zero]

theorem lipschitzWith_truncatedLinear :
    LipschitzWith 2 (fun t : ℝ => max (1 - 2 * t) 0) := by
  have h : LipschitzWith 2 (fun t : ℝ => 1 - 2 * t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have heq : (1 - 2 * x) - (1 - 2 * y) = -2 * (x - y) := by ring
    rw [heq, abs_mul]
    norm_num
  exact h.max_const 0

theorem hasDerivAt_truncatedLinear {t : ℝ} (ht : t ≠ 1 / 2) :
    HasDerivAt (fun s : ℝ => max (1 - 2 * s) 0) (if t < 1 / 2 then -2 else 0) t := by
  by_cases hlt : t < 1 / 2
  · simp only [ite_eq_left hlt]
    have hlin : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) t := by
      have hh := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)
      change HasDerivAt (fun s : ℝ => 1 - 2 * s) (0 - 2 * 1) t at hh
      convert hh using 1
      norm_num
    apply hlin.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hlt] with s hs
    exact max_eq_left (by linarith)
  · simp only [ite_eq_right hlt]
    have hgt : (1 / 2 : ℝ) < t := lt_of_le_of_ne (le_of_not_gt hlt) ht.symm
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hgt] with s hs
    exact max_eq_right (by linarith)


end Real
end
