/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.EntropyAverages
import RicciFlow.CheegerJiangNaber.Entropy.DyadicTruncation

/-! Summed actual packing averages of the radius-truncated dyadic differences. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The actual packing average of a truncated dyadic difference on an open ball. -/
def NeckGeometry.truncatedBallAverage (N : NeckGeometry n k δ η p)
    (W : ℝ → X → ℝ) (s : ℝ) (x : X) : ℝ≥0∞ :=
  (neckPackingMeasure k N.centers N.radius (ball x s))⁻¹ *
    ∫⁻ y in ball x s, N.truncatedDyadicDifference W s y
      ∂neckPackingMeasure k N.centers N.radius

theorem NeckGeometry.measurable_truncatedBallAverage (N : NeckGeometry n k δ η p)
    [SFinite (neckPackingMeasure k N.centers N.radius)]
    {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W)) (s : ℝ) :
    Measurable (N.truncatedBallAverage W s) :=
  (measurable_measure_openBall (neckPackingMeasure k N.centers N.radius) s).inv.mul
    (measurable_lintegral_openBall (neckPackingMeasure k N.centers N.radius)
      (N.measurable_truncatedDyadicDifference hW s) s)

/-- The fixed single-scale coefficient passes through the complete dyadic
sum. Every scale is in the source range r<=2^(-5), and all averages use the
same actual packing measure. No entropy monotonicity is assumed here. -/
theorem HasAdmissibleNeckPackingBounds.lintegral_dyadic_truncated_ball_averages_le
    {N : NeckGeometry n k δ η p} {B : ℝ} (h : HasAdmissibleNeckPackingBounds N B)
    (hB : 1 ≤ B) {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W))
    (hsmall : ∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) :
    (∫⁻ x in N.centers ∩ ball p (15 / 8),
      ∑' j : ℕ, N.truncatedBallAverage W (dyadicScale (5 + j)) x
        ∂neckPackingMeasure k N.centers N.radius) ≤
    ENNReal.ofReal (B ^ 2 * (4 : ℝ) ^ k) *
      ∫⁻ y in ball p (31 / 16), ∑' j : ℕ, N.truncatedDyadicDifference W (dyadicScale (5 + j)) y
        ∂neckPackingMeasure k N.centers N.radius := by
  let μ := neckPackingMeasure k N.centers N.radius
  let : SigmaFinite μ := h.sigmaFinite_packingMeasure
  have hAvg (j : ℕ) := N.measurable_truncatedBallAverage hW (dyadicScale (5 + j))
  have hDiff (j : ℕ) := N.measurable_truncatedDyadicDifference hW (dyadicScale (5 + j))
  calc
    _ = ∑' j : ℕ, ∫⁻ x in N.centers ∩ ball p (15 / 8),
        N.truncatedBallAverage W (dyadicScale (5 + j)) x ∂μ :=
      lintegral_tsum (fun j => (hAvg j).aemeasurable)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (B ^ 2 * (4 : ℝ) ^ k) *
        ∫⁻ y in ball p (31 / 16), N.truncatedDyadicDifference W (dyadicScale (5 + j)) y ∂μ := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hs : dyadicScale (5 + j) ≤ 1 / 32 := by
        have hh : dyadicScale (5 + j) ≤ dyadicScale 5 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right 5 j)
        norm_num [dyadicScale] at hh ⊢
        exact hh
      exact h.lintegral_truncated_ball_averages_le hB hW hsmall
        ⟨dyadicScale (5 + j), (dyadicScale_pos _).le⟩ (dyadicScale_pos _) hs
    _ = ENNReal.ofReal (B ^ 2 * (4 : ℝ) ^ k) *
        ∑' j : ℕ, ∫⁻ y in ball p (31 / 16), N.truncatedDyadicDifference W (dyadicScale (5 + j)) y
          ∂μ := ENNReal.tsum_mul_left
    _ = _ := by rw [lintegral_tsum (fun j => (hDiff j).aemeasurable)]

/-- A positive-time entropy bound closes the conditional dyadic Fubini
estimate. At zero-radius centers the upper bound is an explicit hypothesis;
no value at time zero is used. The constant epsilon measures the difference
from the first clamped upper time, exactly as in telescoping. -/
theorem HasAdmissibleNeckPackingBounds.lintegral_dyadic_averages_le_of_entropy_budget
    {N : NeckGeometry n k δ η p} {B : ℝ} (h : HasAdmissibleNeckPackingBounds N B)
    (hB : 1 ≤ B) {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W))
    (hsmall : ∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128)
    {ε : ℝ}
    (hmono : ∀ x : N.centers, (x : X) ∈ ball p (31 / 16) →
      AntitoneOn (fun t => W t (x : X)) (Ioc 0 2))
    (hbudget : ∀ x : N.centers, (x : X) ∈ ball p (31 / 16) → ∃ L : ℝ,
      (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 → W t (x : X) ≤ L) ∧
      L - radiusTruncatedFunction W N.extendedRadius (2 * dyadicScale 5 ^ 2) (x : X) ≤ ε) :
    (∫⁻ x in N.centers ∩ ball p (15 / 8),
      ∑' j : ℕ, N.truncatedBallAverage W (dyadicScale (5 + j)) x
        ∂neckPackingMeasure k N.centers N.radius) ≤
    ENNReal.ofReal (B ^ 2 * (4 : ℝ) ^ k) * ENNReal.ofReal ε *
      neckPackingMeasure k N.centers N.radius (ball p (31 / 16)) := by
  apply (h.lintegral_dyadic_truncated_ball_averages_le hB hW hsmall).trans
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻ _y in ball p (31 / 16), ENNReal.ofReal ε
        ∂neckPackingMeasure k N.centers N.radius := by
      apply lintegral_mono_ae
      have hc := (ae_restrict_of_ae N.ae_mem_centers_packingMeasure :
        ∀ᵐ y ∂(neckPackingMeasure k N.centers N.radius).restrict (ball p (31 / 16)),
          y ∈ N.centers)
      filter_upwards [hc, ae_restrict_mem isOpen_ball.measurableSet] with y hy hyT
      let x : N.centers := ⟨y, hy⟩
      obtain ⟨L, hL, hε⟩ := hbudget x hyT
      have hrT : (N.extendedRadius y : ℝ) ^ 2 / 4 ≤ 2 := by
        change (N.extendedRadius (x : X) : ℝ) ^ 2 / 4 ≤ 2
        rw [N.extendedRadius_center]
        have hs := hsmall x
        have hsq := (sq_le_sq₀ (N.radius x).coe_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 128)).mpr hs
        nlinarith
      have hh := radiusTruncatedFunction_dyadic_sum_le W N.extendedRadius y 5
        (by norm_num [dyadicScale] : 2 * dyadicScale 5 ^ 2 ≤ 2) hrT (hmono x hyT)
        (by simpa only [show y = (x : X) from rfl, N.extendedRadius_center] using hL)
      exact hh.trans (ENNReal.ofReal_le_ofReal hε)
    _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ]

end CheegerJiangNaber
