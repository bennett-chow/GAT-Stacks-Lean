/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.TimeSliceBound

/-! # Endpoint bounds from weighted time energy -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace RicciFlow.Analysis.Calculus

private theorem time_integral_bounds
    {a b T L D A k C : ℝ} {g G : ℝ → ℝ}
    (hab : a < b) (hbT : b < T) (hL : 0 ≤ L) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hg : ContinuousOn g (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hGpos : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hpoint : ∀ t ∈ Icc a b, g t ≤ L * (T - t) ^ 2 * G t + 2 * D)
    (hint : (∫ t in a..b, (T - t) * G t) ≤ C) :
    (∫ t in a..b, g t) ≤ L * (T - a) * C + 2 * D * (b - a) ∧
    (∫ t in a..b, A / (T - t) + k * (T - t) * G t) ≤
      A * (b - a) / (T - b) + k * C := by
  have ht (t : ℝ) (ht : t ∈ Icc a b) : 0 < T - t := sub_pos.mpr (ht.2.trans_lt hbT)
  have hτ : ContinuousOn (fun t : ℝ => T - t) (Icc a b) :=
    continuous_const.continuousOn.sub continuous_id.continuousOn
  have hE : IntervalIntegrable (fun t => (T - t) * G t) volume a b :=
    (hτ.mul hG).intervalIntegrable_of_Icc hab.le
  have hφ : ContinuousOn (fun t => A / (T - t) + k * (T - t) * G t) (Icc a b) :=
    (continuous_const.continuousOn.div hτ (fun t ht' => (ht t ht').ne')).add
      ((continuous_const.continuousOn.mul hτ).mul hG)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (hg.intervalIntegrable_of_Icc hab.le)
    ((hE.const_mul (L * (T - a))).add
      (show IntervalIntegrable (fun _ : ℝ => 2 * D) volume a b from intervalIntegrable_const))
    (fun t ht' => (hpoint t ht').trans (by
      have hh := mul_nonneg (show 0 ≤ L * (T - t) * G t by
        exact mul_nonneg (mul_nonneg hL (ht t ht').le) (hGpos t ht'))
        (sub_nonneg.mpr ht'.1)
      nlinarith only [hh]))
  have hiφ := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (hφ.intervalIntegrable_of_Icc hab.le)
    ((show IntervalIntegrable (fun _ : ℝ => A / (T - b)) volume a b from
      intervalIntegrable_const).add (hE.const_mul k)) (fun t ht' => by
      have hd := div_le_div_of_nonneg_left hA (sub_pos.mpr hbT)
        (show T - b ≤ T - t by linarith only [ht'.2])
      nlinarith only [hd])
  rw [intervalIntegral.integral_add (hE.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hi
  rw [intervalIntegral.integral_add intervalIntegrable_const (hE.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hiφ
  simp only [smul_eq_mul] at hi hiφ
  have hc := mul_le_mul_of_nonneg_left hint
    (mul_nonneg hL (sub_pos.mpr (hab.trans hbT)).le)
  have hkc := mul_le_mul_of_nonneg_left hint hk
  constructor
  · nlinarith only [hi, hc]
  · rw [show (b - a) * (A / (T - b)) = A * (b - a) / (T - b) by ring] at hiφ
    linarith only [hiφ, hkc]

/-- A weighted square-energy majorant and upper derivative bound control
the right endpoint without requiring integrability of the derivative. -/
theorem right_endpoint_le_time_energy
    {a b T L D A k C : ℝ} {g G : ℝ → ℝ}
    (hab : a < b) (hbT : b < T) (hL : 0 ≤ L) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t)
    (hG : ContinuousOn G (Icc a b)) (hGpos : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hpoint : ∀ t ∈ Icc a b, g t ≤ L * (T - t) ^ 2 * G t + 2 * D)
    (hint : (∫ t in a..b, (T - t) * G t) ≤ C)
    (hle : ∀ t ∈ Ioo a b, deriv g t ≤ A / (T - t) + k * (T - t) * G t) :
    g b ≤ (L * (T - a) * C + 2 * D * (b - a)) / (b - a) +
      A * (b - a) / (T - b) + k * C := by
  have ht (t : ℝ) (ht : t ∈ Icc a b) : 0 < T - t := sub_pos.mpr (ht.2.trans_lt hbT)
  have hτ : ContinuousOn (fun t : ℝ => T - t) (Icc a b) :=
    continuous_const.continuousOn.sub continuous_id.continuousOn
  have hφ : ContinuousOn (fun t => A / (T - t) + k * (T - t) * G t) (Icc a b) :=
    (continuous_const.continuousOn.div hτ (fun t ht' => (ht t ht').ne')).add
      ((continuous_const.continuousOn.mul hτ).mul hG)
  have hp (t : ℝ) (ht' : t ∈ Icc a b) : 0 ≤ A / (T - t) + k * (T - t) * G t :=
    add_nonneg (div_nonneg hA (ht t ht').le)
      (mul_nonneg (mul_nonneg hk (ht t ht').le) (hGpos t ht'))
  have he := right_endpoint_le_average_add_integral hab hg hd hφ hp hle
  obtain ⟨hi, hs⟩ := time_integral_bounds hab hbT hL hA hk hg hG hGpos hpoint hint
  have hi' := div_le_div_of_nonneg_right hi (sub_pos.mpr hab).le
  linarith only [he, hi', hs]

/-- A weighted square-energy majorant and lower derivative bound control
the left endpoint by the following interval. -/
theorem left_endpoint_le_time_energy
    {a b T L D A k C : ℝ} {g G : ℝ → ℝ}
    (hab : a < b) (hbT : b < T) (hL : 0 ≤ L) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t)
    (hG : ContinuousOn G (Icc a b)) (hGpos : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hpoint : ∀ t ∈ Icc a b, g t ≤ L * (T - t) ^ 2 * G t + 2 * D)
    (hint : (∫ t in a..b, (T - t) * G t) ≤ C)
    (hle : ∀ t ∈ Ioo a b, -deriv g t ≤ A / (T - t) + k * (T - t) * G t) :
    g a ≤ (L * (T - a) * C + 2 * D * (b - a)) / (b - a) +
      A * (b - a) / (T - b) + k * C := by
  have ht (t : ℝ) (ht : t ∈ Icc a b) : 0 < T - t := sub_pos.mpr (ht.2.trans_lt hbT)
  have hτ : ContinuousOn (fun t : ℝ => T - t) (Icc a b) :=
    continuous_const.continuousOn.sub continuous_id.continuousOn
  have hφ : ContinuousOn (fun t => A / (T - t) + k * (T - t) * G t) (Icc a b) :=
    (continuous_const.continuousOn.div hτ (fun t ht' => (ht t ht').ne')).add
      ((continuous_const.continuousOn.mul hτ).mul hG)
  have hp (t : ℝ) (ht' : t ∈ Icc a b) : 0 ≤ A / (T - t) + k * (T - t) * G t :=
    add_nonneg (div_nonneg hA (ht t ht').le)
      (mul_nonneg (mul_nonneg hk (ht t ht').le) (hGpos t ht'))
  have he := left_endpoint_le_average_add_integral hab hg hd hφ hp hle
  obtain ⟨hi, hs⟩ := time_integral_bounds hab hbT hL hA hk hg hG hGpos hpoint hint
  have hi' := div_le_div_of_nonneg_right hi (sub_pos.mpr hab).le
  linarith only [he, hi', hs]

end RicciFlow.Analysis.Calculus
