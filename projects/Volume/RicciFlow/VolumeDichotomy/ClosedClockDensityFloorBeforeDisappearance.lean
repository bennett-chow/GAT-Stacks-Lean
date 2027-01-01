/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Distinguished density stays positive when the age-weighted potential decreases -/
noncomputable section
open Set
namespace RicciFlow.VolumeDichotomy

/-- A one-sided bound for the age-weighted calibrated potential at one initial clock
point supplies a single positive density floor all the way up to a finite negative time. -/
theorem density_floor_of_age_weighted_clock_bound (n : ℕ) (W : ℝ) (v : ℝ → ℝ)
    {s T : ℝ} (neg : T < 0) (pos : ∀ t ∈ Ico s T, 0 < v t) :
    let F (t : ℝ) := -Real.log (v t) - (n : ℝ) / 2 * Real.log (4 * Real.pi * (0-t)) - W
    (∀ t ∈ Ico s T, (0-t)*F t ≤ (0-s)*F s) →
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ico s T, d ≤ v t := by
  intro F bound
  let B := max 0 ((0-s)*F s)
  let K := B / (0-T) + W + (n : ℝ)/2 * Real.log (4 * Real.pi * (0-s))
  refine ⟨Real.exp (-K),Real.exp_pos _,?_⟩
  intro t ht
  have ap : 0 < 0-T := sub_pos.mpr neg
  have cap : F t ≤ B / (0-T) := by
    rcases le_or_gt (F t) 0 with h | h
    · exact h.trans (div_nonneg (le_max_left _ _) ap.le)
    · apply (le_div_iff₀ ap).mpr
      calc
        F t * (0-T) ≤ F t * (0-t) := mul_le_mul_of_nonneg_left (sub_le_sub_left ht.2.le _) h.le
        _ = (0-t)*F t := mul_comm _ _
        _ ≤ B := (bound _ ht).trans (le_max_right _ _)
  have scale : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have vol := Real.log_le_log (mul_pos scale (sub_pos.mpr (ht.2.trans neg)))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 _) scale.le)
  have term := mul_le_mul_of_nonneg_left vol (by positivity : 0 ≤ (n : ℝ)/2)
  rw [← Real.exp_log (pos t ht)]
  apply Real.exp_le_exp.mpr
  dsimp only [F] at cap
  dsimp only [K]
  linarith only [cap,term]

end RicciFlow.VolumeDichotomy
