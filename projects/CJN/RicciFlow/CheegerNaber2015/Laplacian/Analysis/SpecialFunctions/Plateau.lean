/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile

/-! Increasing smooth plateaus with fixed derivative bounds after affine rescaling. -/
noncomputable section
open Set
open scoped ContDiff
namespace DifferentialGeometry.Analysis

private theorem increasing_profile_deriv (a b t : ℝ) :
    deriv (fun s => CutoffProfile.value (2 - (s - a) / (b - a))) t =
      -deriv CutoffProfile.value (2 - (t - a) / (b - a)) / (b - a) := by
  have ht := HasDerivAt.const_sub (2 : ℝ)
    (((hasDerivAt_id t).sub_const a).div_const (b - a))
  have h := ((CutoffProfile.contDiff.differentiable (by simp)
    (2 - (t - a) / (b - a))).hasDerivAt.comp t ht).deriv
  simp only [Function.comp_def, id_eq] at h
  convert h using 1
  ring

private theorem increasing_profile_deriv2 (a b t : ℝ) (hab : a < b) :
    deriv (deriv (fun s => CutoffProfile.value (2 - (s - a) / (b - a)))) t =
      deriv (deriv CutoffProfile.value) (2 - (t - a) / (b - a)) / (b - a) ^ 2 := by
  have hd : Differentiable ℝ (deriv CutoffProfile.value) :=
    ((CutoffProfile.contDiff.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).deriv' (n := 1)).differentiable
      (by simp)
  rw [show deriv (fun s => CutoffProfile.value (2 - (s - a) / (b - a))) =
      (fun s => -deriv CutoffProfile.value (2 - (s - a) / (b - a)) / (b - a)) from
    funext (increasing_profile_deriv a b)]
  have ht := HasDerivAt.const_sub (2 : ℝ)
    (((hasDerivAt_id t).sub_const a).div_const (b - a))
  have h := ((((hd (2 - (t - a) / (b - a))).hasDerivAt.comp t ht).neg).div_const (b - a)).deriv
  simp only [Function.comp_def, id_eq] at h
  convert h using 1
  field_simp [sub_ne_zero.mpr hab.ne']

/-- One smooth increasing plateau is zero below a, one above b, takes values
in the unit interval, and has derivative bounds depending only on b-a. -/
theorem exists_smooth_plateau_with_derivative_bounds {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ≤ a, ψ t = 0) ∧ (∀ t, b ≤ t → ψ t = 1) ∧
      (∀ t, |deriv ψ t| ≤ CutoffProfile.derivBound / (b - a)) ∧
      (∀ t, |deriv (deriv ψ) t| ≤ CutoffProfile.derivBound / (b - a) ^ 2) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun t => CutoffProfile.value (2 - (t - a) / (b - a)),
    CutoffProfile.contDiff.comp (contDiff_const.sub
      ((contDiff_id.sub contDiff_const).div_const (b - a))),
    fun t => CutoffProfile.mem_Icc _, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply CutoffProfile.zero_of_two_le
    have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le
    linarith
  · intro t ht
    apply CutoffProfile.one_of_le_one
    have h : 1 ≤ (t - a) / (b - a) := (one_le_div hd).mpr (by linarith)
    linarith
  · intro t
    rw [increasing_profile_deriv, abs_div, abs_neg, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (CutoffProfile.abs_deriv_le_derivBound _) hd.le
  · intro t
    rw [increasing_profile_deriv2 a b t hab, abs_div, abs_of_nonneg (sq_nonneg (b - a))]
    exact div_le_div_of_nonneg_right (CutoffProfile.abs_deriv2_le_derivBound _) (sq_nonneg _)

end DifferentialGeometry.Analysis
