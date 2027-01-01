/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth logarithmic amplitudes with a zero initial interval

ER-MODEL-zero-initial-entropy: scalar PDE data only. No assertion about
canonical Ricci-flow kernel entropies or heat-kernel existence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Real.LogarithmicCutoff

private def cutoff (t : ℝ) : ℝ := Real.smoothTransition (t - 1)
private def rate (t : ℝ) : ℝ := cutoff t / t
private def primitive (t : ℝ) : ℝ := ∫ u in 0..t, rate u

private theorem cutoff_zero {t : ℝ} (ht : t ≤ 1) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem cutoff_one {t : ℝ} (ht : 2 ≤ t) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := Real.smoothTransition.nonneg _
private theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := Real.smoothTransition.le_one _
private theorem cutoff_contDiff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
private theorem cutoff_monotone : Monotone cutoff :=
  Real.smoothTransition.monotone.comp (fun _ _ h => sub_le_sub_right h _)
private theorem cutoff_deriv_nonneg (t : ℝ) : 0 ≤ deriv cutoff t := cutoff_monotone.deriv_nonneg

private theorem rate_zero {t : ℝ} (ht : t ≤ 1) : rate t = 0 := by
  rw [rate, cutoff_zero ht, zero_div]
private theorem rate_contDiff : ContDiff ℝ ∞ rate := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    apply (show ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) 0 from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
    exact rate_zero hs.le
  · exact cutoff_contDiff.contDiffAt.div contDiffAt_id ht

private theorem rate_nonneg (t : ℝ) : 0 ≤ rate t := by
  by_cases ht : t ≤ 1
  · rw [rate_zero ht]
  · exact div_nonneg (cutoff_nonneg t) (by linarith)

private theorem primitive_hasDerivAt (t : ℝ) : HasDerivAt primitive (rate t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (rate_contDiff.continuous.intervalIntegrable (μ := volume) _ _)
    rate_contDiff.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    rate_contDiff.continuous.continuousAt

private theorem primitive_contDiff : ContDiff ℝ ∞ primitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (primitive_hasDerivAt t).differentiableAt, ?_⟩
  have heq : deriv primitive = rate := funext fun t => (primitive_hasDerivAt t).deriv
  rw [heq]
  exact rate_contDiff

private theorem primitive_zero {t : ℝ} (ht : t ≤ 1) : primitive t = 0 := by
  unfold primitive
  calc
    (∫ u in 0..t, rate u) = ∫ u in 0..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      apply rate_zero
      exact hu.2.trans (max_le (by norm_num) ht)
    _ = 0 := by simp

private theorem primitive_monotone : Monotone primitive :=
  monotone_of_deriv_nonneg (fun t => (primitive_hasDerivAt t).differentiableAt)
    (fun t => by rw [(primitive_hasDerivAt t).deriv]; exact rate_nonneg t)

private def correction : ℝ := Real.log 2 - primitive 2

private theorem primitive_two_bounds : 0 ≤ primitive 2 ∧ primitive 2 ≤ Real.log 2 := by
  have hzero : primitive 1 = 0 := primitive_zero le_rfl
  have hsplit : primitive 2 = ∫ u in 1..2, rate u := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (rate_contDiff.continuous.intervalIntegrable (μ := volume) 0 1)
      (rate_contDiff.continuous.intervalIntegrable (μ := volume) 1 2)
    change primitive 1 + (∫ u in 1..2, rate u) = primitive 2 at h
    simpa [hzero] using h.symm
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 2 :=
    (show ContinuousOn (fun u : ℝ => u⁻¹) (uIcc 1 2) from
      continuousOn_id.inv₀ (fun u hu => by
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one hu.1))).intervalIntegrable
  have hintegral : (∫ u in (1 : ℝ)..2, u⁻¹) = Real.log 2 := by
    rw [integral_inv (by norm_num [uIcc_of_le])]
    simp
  refine ⟨?_, ?_⟩
  · exact (show primitive 0 = 0 from primitive_zero (by norm_num)) ▸
      primitive_monotone (by norm_num : (0 : ℝ) ≤ 2)
  · rw [hsplit, ← hintegral]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (rate_contDiff.continuous.intervalIntegrable (μ := volume) 1 2) hinv
    intro u hu
    exact (div_le_div_of_nonneg_right (cutoff_le_one u) (by linarith [hu.1])).trans_eq
      (one_div u)

private theorem correction_bounds : 0 ≤ correction ∧ correction ≤ Real.log 2 := by
  unfold correction
  constructor <;> linarith [primitive_two_bounds]

private theorem primitive_eq_log {t : ℝ} (ht : 2 ≤ t) :
    primitive t = Real.log t - correction := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (rate_contDiff.continuous.intervalIntegrable (μ := volume) 0 2)
    (rate_contDiff.continuous.intervalIntegrable (μ := volume) 2 t)
  change primitive 2 + (∫ u in 2..t, rate u) = primitive t at hsplit
  have hi : (∫ u in 2..t, rate u) = Real.log t - Real.log 2 := by
    calc
      (∫ u in 2..t, rate u) = ∫ u in 2..t, u⁻¹ := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le ht] at hu
        rw [rate, cutoff_one hu.1, one_div]
      _ = Real.log (t / 2) := integral_inv (by rw [uIcc_of_le ht]; intro h; linarith [h.1])
      _ = Real.log t - Real.log 2 := Real.log_div (by linarith) (by norm_num)
  rw [hi] at hsplit
  unfold correction
  linarith

/-- Smooth primitive scaled so its value at time one is exactly the prescribed Z. -/
def amplitude (Z t : ℝ) : ℝ := primitive (t * Real.exp (Z + correction))
/-- The smooth activation used by the logarithmic amplitude. -/
def activation (Z t : ℝ) : ℝ := cutoff (t * Real.exp (Z + correction))

/-- The logarithmic amplitude is globally smooth, including time zero. -/
theorem amplitude_contDiff (Z : ℝ) : ContDiff ℝ ∞ (amplitude Z) :=
  primitive_contDiff.comp (contDiff_id.mul contDiff_const)

/-- The amplitude has exactly zero initial value. -/
theorem amplitude_zero (Z : ℝ) : amplitude Z 0 = 0 := by
  simp only [amplitude, zero_mul]
  exact primitive_zero (by norm_num)

/-- The prescribed normalization is achieved exactly at time one. -/
theorem amplitude_one {Z : ℝ} (hZ : Real.log 2 < Z) : amplitude Z 1 = Z := by
  have hexp : 2 ≤ Real.exp (Z + correction) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact (Real.exp_le_exp).mpr (by linarith [correction_bounds])
  simp only [amplitude, one_mul]
  rw [primitive_eq_log hexp, Real.log_exp]
  ring

/-- The logarithmic amplitude is nondecreasing. -/
theorem amplitude_monotone (Z : ℝ) : Monotone (amplitude Z) :=
  primitive_monotone.comp (fun _ _ h => mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)

/-- The amplitude stays between zero and its prescribed terminal value. -/
theorem amplitude_bounds {Z t : ℝ} (hZ : Real.log 2 < Z) (ht : t ∈ Icc 0 1) :
    0 ≤ amplitude Z t ∧ amplitude Z t ≤ Z := by
  constructor
  · rw [← amplitude_zero Z]
    exact amplitude_monotone Z ht.1
  · exact (amplitude_monotone Z ht.2).trans_eq (amplitude_one hZ)

/-- The amplitude derivative is the activation divided by time away from zero. -/
theorem amplitude_hasDerivAt (Z : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (amplitude Z) (activation Z t / t) t := by
  have h := (primitive_hasDerivAt (t * Real.exp (Z + correction))).comp t
    ((hasDerivAt_id t).mul_const (Real.exp (Z + correction)))
  convert h using 1
  · rfl
  · change cutoff (t * Real.exp (Z + correction)) / t =
      cutoff (t * Real.exp (Z + correction)) / (t * Real.exp (Z + correction)) *
        (1 * Real.exp (Z + correction))
    field_simp [ht, Real.exp_ne_zero]

/-- The activation is globally smooth. -/
theorem activation_contDiff (Z : ℝ) : ContDiff ℝ ∞ (activation Z) :=
  cutoff_contDiff.comp (contDiff_id.mul contDiff_const)
/-- The activation is nondecreasing. -/
theorem activation_monotone (Z : ℝ) : Monotone (activation Z) :=
  cutoff_monotone.comp (fun _ _ h => mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
/-- The activation takes values in the unit interval. -/
theorem activation_bounds (Z t : ℝ) : 0 ≤ activation Z t ∧ activation Z t ≤ 1 :=
  ⟨cutoff_nonneg _, cutoff_le_one _⟩
/-- The activation derivative is nonnegative. -/
theorem activation_deriv_nonneg (Z t : ℝ) : 0 ≤ deriv (activation Z) t :=
  (activation_monotone Z).deriv_nonneg

/-- The amplitude vanishes on a whole positive initial interval. -/
theorem amplitude_vanishes_near_zero (Z : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ≤ δ, amplitude Z t = 0 := by
  refine ⟨(Real.exp (Z + correction))⁻¹, inv_pos.mpr (Real.exp_pos _), ?_⟩
  intro t ht
  apply primitive_zero
  have h := mul_le_mul_of_nonneg_right ht (Real.exp_pos (Z + correction)).le
  simpa using h

/-- The activation has reached one at the terminal time. -/
theorem activation_one {Z : ℝ} (hZ : Real.log 2 < Z) : activation Z 1 = 1 := by
  apply cutoff_one
  simp only [one_mul]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact (Real.exp_le_exp).mpr (by linarith [correction_bounds])

end Real.LogarithmicCutoff
