/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.AtomicScalePacking
import RicciFlow.CheegerJiangNaber.Necks.LocalPackingFiniteness
import RicciFlow.MeasureTheory.Geometry.OpenBallTonelli

/-! Actual truncated ball-average bounds on the source good-set buffers.
Entropy-specific regularity and monotonicity are separate inputs. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The nonnegative dyadic difference of the actual radius-truncated function. -/
def NeckGeometry.truncatedDyadicDifference (N : NeckGeometry n k δ η p)
    (W : ℝ → X → ℝ) (s : ℝ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal |radiusTruncatedFunction W N.extendedRadius (s ^ 2 / 2) x -
    radiusTruncatedFunction W N.extendedRadius (2 * s ^ 2) x|

theorem NeckGeometry.measurable_truncatedDyadicDifference (N : NeckGeometry n k δ η p)
    {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W)) (s : ℝ) :
    Measurable (N.truncatedDyadicDifference W s) := by
  have hlo := measurable_radiusTruncatedFunction hW N.measurable_extendedRadius (s ^ 2 / 2)
  have hhi := measurable_radiusTruncatedFunction hW N.measurable_extendedRadius (2 * s ^ 2)
  exact (hlo.sub hhi).abs.ennreal_ofReal

/-- A single-scale Fubini estimate for the actual packing averages. S3
supplies sigma-finiteness; radius truncation supplies the weighted atomic
upper bound. The strict distance kernel retains the open-ball convention.
The constant is exactly B^2*4^k, independent of the tested radius. -/
theorem HasAdmissibleNeckPackingBounds.lintegral_truncated_ball_averages_le
    {N : NeckGeometry n k δ η p} {B : ℝ} (h : HasAdmissibleNeckPackingBounds N B)
    (hB : 1 ≤ B) {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W))
    (hsmall : ∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128)
    (r : ℝ≥0) (hr : 0 < r) (hrmax : (r : ℝ) ≤ 1 / 32) :
    (∫⁻ x in N.centers ∩ ball p (15 / 8),
      (neckPackingMeasure k N.centers N.radius (ball x r))⁻¹ *
        (∫⁻ y in ball x r, N.truncatedDyadicDifference W r y
          ∂neckPackingMeasure k N.centers N.radius)
      ∂neckPackingMeasure k N.centers N.radius) ≤
    ENNReal.ofReal (B ^ 2 * (4 : ℝ) ^ k) *
      ∫⁻ y in ball p (31 / 16), N.truncatedDyadicDifference W r y
        ∂neckPackingMeasure k N.centers N.radius := by
  let μ := neckPackingMeasure k N.centers N.radius
  let : SigmaFinite μ := h.sigmaFinite_packingMeasure
  let S := N.centers ∩ ball p (15 / 8)
  let T := ball p (31 / 16)
  let F := T.indicator (N.truncatedDyadicDifference W r)
  have hS : MeasurableSet S := N.measurable_centers.inter isOpen_ball.measurableSet
  have hT : MeasurableSet T := isOpen_ball.measurableSet
  have hF : Measurable F := (N.measurable_truncatedDyadicDifference hW r).indicator hT
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  let a : ℝ≥0 := ⟨B⁻¹ * (r : ℝ) ^ k, (mul_pos (inv_pos.mpr h.1) (pow_pos hrR k)).le⟩
  let b : ℝ≥0 := ⟨B * (4 * (r : ℝ)) ^ k, (mul_pos h.1 (pow_pos (by positivity) k)).le⟩
  have ha : 0 < a := mul_pos (inv_pos.mpr h.1) (pow_pos hrR k)
  have hlower (x : X) (hx : x ∈ S) : (a : ℝ≥0∞) ≤ μ (ball x r) := by
    have hball : ball x (2 * (r : ℝ)) ⊆ ball p 2 := by
      intro z hz
      have hxp : dist x p < 15 / 8 := hx.2
      have hzx : dist z x < 2 * (r : ℝ) := hz
      have ht := dist_triangle z x p
      change dist z p < 2
      linarith
    have hl := h.lower_at_all_local_scales hB ⟨x, hx.1⟩ r hr
      (by exact_mod_cast (show (r : ℝ) ≤ 1 by linarith)) hball
    have haE : (a : ℝ≥0∞) = ENNReal.ofReal (B⁻¹ * (r : ℝ) ^ k) :=
      (ENNReal.ofReal_coe_nnreal (p := a)).symm
    rw [haE]
    exact hl
  have hupper : ∀ᵐ y ∂μ, μ (ball y r) * F y ≤ (b : ℝ≥0∞) * F y := by
    filter_upwards [N.ae_mem_centers_packingMeasure] with y hy
    by_cases hyT : y ∈ T
    · have hu := h.truncated_difference_mul_ball_le_on_buffer W hsmall ⟨y, hy⟩ hyT r hr hrmax
      have hbE : (b : ℝ≥0∞) = ENNReal.ofReal (B * (4 * (r : ℝ)) ^ k) :=
        (ENNReal.ofReal_coe_nnreal (p := b)).symm
      rw [hbE]
      simpa only [F, indicator_of_mem hyT, NeckGeometry.truncatedDyadicDifference] using hu
    · simp only [F, indicator_of_notMem hyT, mul_zero, le_refl]
  have H := lintegral_ball_average_le_of_weighted_growth μ hS hF (r : ℝ) ha hlower hupper
  have hcoef : (a : ℝ≥0∞)⁻¹ * b = ENNReal.ofReal (B ^ 2 * (4 : ℝ) ^ k) := by
    have hnn : a⁻¹ * b = ⟨B ^ 2 * (4 : ℝ) ^ k, by positivity⟩ := by
      apply NNReal.coe_injective
      change (B⁻¹ * (r : ℝ) ^ k)⁻¹ * (B * (4 * (r : ℝ)) ^ k) = B ^ 2 * 4 ^ k
      field_simp
      ring
    have hc : (a : ℝ≥0∞)⁻¹ * b = ((a⁻¹ * b : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_inv ha.ne']
    rw [hc, hnn]
    exact (ENNReal.ofReal_eq_coe_nnreal (by positivity : 0 ≤ B ^ 2 * (4 : ℝ) ^ k)).symm
  rw [hcoef, lintegral_indicator hT] at H
  apply le_of_eq_of_le _ H
  apply setLIntegral_congr_fun hS
  intro x hx
  apply congrArg (fun q : ℝ≥0∞ => (μ (ball x r))⁻¹ * q)
  apply setLIntegral_congr_fun isOpen_ball.measurableSet
  intro y hy
  have hyT : y ∈ T := by
    have hxp : dist x p < 15 / 8 := hx.2
    have hyx : dist y x < (r : ℝ) := hy
    have ht := dist_triangle y x p
    change dist y p < 31 / 16
    linarith
  exact (indicator_of_mem hyT _).symm

end CheegerJiangNaber
