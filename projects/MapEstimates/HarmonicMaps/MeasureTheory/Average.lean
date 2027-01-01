/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-!
# Comparing averages on nested sets

Nonnegative integrals are monotone under restriction; averages acquire the exact
ratio of the set measures. The finite positive measure hypotheses are explicit.
-/

open MeasureTheory Set Filter
open scoped ENNReal
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
/-- Almost-everywhere order passes to the average of integrable real functions. -/
theorem average_mono_ae {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : f ≤ᵐ[μ] g) :
    (⨍ y, f y ∂μ) ≤ ⨍ y, g y ∂μ :=
  integral_mono_ae hf.to_average hg.to_average
    (hle.filter_mono (Measure.ae_smul_measure_le _))

/-- An average on a subset is bounded by the larger-set average times the mass ratio. -/
theorem setAverage_le_mul_setAverage_of_subset {s t : Set α} (hst : s ⊆ t)
    {f : α → ℝ} (hf : IntegrableOn f t μ) (hf0 : 0 ≤ᵐ[μ.restrict t] f)
    (hs0 : μ s ≠ 0) (htop : μ t ≠ ∞) :
    (⨍ x in s, f x ∂μ) ≤ (μ.real t / μ.real s) * ⨍ x in t, f x ∂μ := by
  have hstfin : μ s ≠ ∞ := ne_top_of_le_ne_top htop (measure_mono hst)
  have ht0 : μ t ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hs0).trans_le (measure_mono hst))
  have hsreal : 0 < μ.real s := ENNReal.toReal_pos hs0 hstfin
  have htreal : 0 < μ.real t := ENNReal.toReal_pos ht0 htop
  have hi := setIntegral_mono_set hf hf0 (Eventually.of_forall fun x hx => hst hx)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc
    _ ≤ (μ.real s)⁻¹ * ∫ x in t, f x ∂μ := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hsreal.le)
    _ = _ := by field_simp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
/-- Contained balls, possibly with different centers, carry the exact volume-ratio factor. -/
theorem average_ball_le_mul_average_ball_of_subset (a b : E) {s r : ℝ} (hs : 0 < s)
    (hball : Metric.ball a s ⊆ Metric.ball b r)
    {f : E → ℝ} (hf : IntegrableOn f (Metric.ball b r) μ)
    (hf0 : 0 ≤ᵐ[μ.restrict (Metric.ball b r)] f) :
    (⨍ x in Metric.ball a s, f x ∂μ) ≤ (r / s) ^ Module.finrank ℝ E *
      ⨍ x in Metric.ball b r, f x ∂μ := by
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg
    (Metric.mem_ball.mp (hball (Metric.mem_ball_self hs)))
  have hcomp := setAverage_le_mul_setAverage_of_subset hball hf hf0
    (Metric.measure_ball_pos μ a hs).ne' (measure_ball_lt_top (μ := μ) (x := b) (r := r)).ne
  have hm (c : E) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball c t) = t ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ c ht,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hunit : μ.real (Metric.ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 (by norm_num : (0 : ℝ) < 1)).ne'
      (measure_ball_lt_top (μ := μ) (x := 0) (r := 1)).ne).ne'
  rw [hm b r hr, hm a s hs, mul_div_mul_right _ _ hunit, ← div_pow] at hcomp
  exact hcomp

/-- Nested concentric ball averages carry the exact volume-ratio factor. -/
theorem average_ball_le_mul_average_ball (a : E) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    {f : E → ℝ} (hf : IntegrableOn f (Metric.ball a r) μ)
    (hf0 : 0 ≤ᵐ[μ.restrict (Metric.ball a r)] f) :
    (⨍ x in Metric.ball a s, f x ∂μ) ≤ (r / s) ^ Module.finrank ℝ E *
      ⨍ x in Metric.ball a r, f x ∂μ :=
  average_ball_le_mul_average_ball_of_subset μ a a hs (Metric.ball_subset_ball hsr) hf hf0
end MeasureTheory
