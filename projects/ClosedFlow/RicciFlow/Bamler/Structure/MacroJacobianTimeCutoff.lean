/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff

/-! # A fixed original-band cutoff for the macroscopic Jacobian heat test -/
set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped ContDiff
namespace RicciFlow.Bamler.Structure

/-- The fixed time cutoff, supported in the original macroscopic band and
identically one on the entire slicing band and its preceding unit history. -/
def macroJacobianTimeCutoff (t : ℝ) : ℝ :=
  timeCutoff (-4) (-3) t * backwardTimeCutoff (-1) (-1 / 2) t

theorem macroJacobianTimeCutoff_contDiff : ContDiff ℝ ∞ macroJacobianTimeCutoff :=
  (contDiff_timeCutoff (-4) (-3)).mul (contDiff_backwardTimeCutoff (-1) (-1 / 2))

theorem macroJacobianTimeCutoff_mem_Icc (t : ℝ) :
    macroJacobianTimeCutoff t ∈ Icc (0 : ℝ) 1 := by
  have h := timeCutoff_mem_Icc (-4) (-3) t
  have k := backwardTimeCutoff_mem_Icc (-1) (-1 / 2) t
  exact ⟨mul_nonneg h.1 k.1,
    (mul_le_mul_of_nonneg_right h.2 k.1).trans (by simpa only [one_mul] using k.2)⟩

theorem macroJacobianTimeCutoff_eq_one {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) (-1)) :
    macroJacobianTimeCutoff t = 1 := by
  rw [macroJacobianTimeCutoff, timeCutoff_eq_one_of_le (by norm_num) ht.1,
    backwardTimeCutoff_eq_one_of_le (by norm_num) ht.2, mul_one]

theorem macroJacobianTimeCutoff_eq_zero_of_outside {t : ℝ}
    (ht : t ≤ -4 ∨ -1 / 2 ≤ t) : macroJacobianTimeCutoff t = 0 := by
  rcases ht with ht | ht
  · rw [macroJacobianTimeCutoff, timeCutoff_eq_zero_of_le (by norm_num) ht, zero_mul]
  · rw [macroJacobianTimeCutoff, backwardTimeCutoff_eq_zero_of_le (by norm_num) ht,
      mul_zero]

theorem abs_deriv_macroJacobianTimeCutoff_le (t : ℝ) :
    |deriv macroJacobianTimeCutoff t| ≤ 3 * timeCutoffDerivConstant := by
  have hd := (hasDerivAt_timeCutoff (-4) (-3) t).mul
    (hasDerivAt_backwardTimeCutoff (-1) (-1 / 2) t)
  change HasDerivAt macroJacobianTimeCutoff _ t at hd
  rw [hd.deriv]
  have h := timeCutoff_mem_Icc (-4) (-3) t
  have k := backwardTimeCutoff_mem_Icc (-1) (-1 / 2) t
  have hD := timeCutoffDeriv_nonneg (by norm_num : (-4 : ℝ) < -3) t
  have kD := backwardTimeCutoffDeriv_nonpos (by norm_num : (-1 : ℝ) < -1 / 2) t
  have hB := timeCutoffDeriv_le (by norm_num : (-4 : ℝ) < -3) t
  have kB := neg_backwardTimeCutoffDeriv_le (by norm_num : (-1 : ℝ) < -1 / 2) t
  have hB' : timeCutoffDeriv (-4) (-3) t ≤ timeCutoffDerivConstant :=
    hB.trans_eq (by ring)
  have kB' : -backwardTimeCutoffDeriv (-1) (-1 / 2) t ≤
      2 * timeCutoffDerivConstant := kB.trans_eq (by ring)
  calc
    _ ≤ |timeCutoffDeriv (-4) (-3) t * backwardTimeCutoff (-1) (-1 / 2) t| +
        |timeCutoff (-4) (-3) t * backwardTimeCutoffDeriv (-1) (-1 / 2) t| := abs_add_le _ _
    _ = timeCutoffDeriv (-4) (-3) t * backwardTimeCutoff (-1) (-1 / 2) t +
        timeCutoff (-4) (-3) t * (-backwardTimeCutoffDeriv (-1) (-1 / 2) t) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg k.1,
        abs_of_nonneg h.1, abs_of_nonpos kD]
    _ ≤ timeCutoffDerivConstant + 2 * timeCutoffDerivConstant := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left k.2 hD).trans (by simpa only [mul_one] using hB')
      · exact (mul_le_mul_of_nonneg_right h.2 (neg_nonneg.mpr kD)).trans
          (by simpa only [one_mul] using kB')
    _ = _ := by ring

end RicciFlow.Bamler.Structure
