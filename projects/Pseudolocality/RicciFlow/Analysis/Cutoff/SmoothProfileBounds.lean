/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Cutoff.SmoothRelativeProfile

/-! # Absolute derivative bounds for the same smooth cutoff profile -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Cutoff

/-- The actual smooth profile has compactly supported first derivative. -/
theorem smoothRelativeProfile_deriv_hasCompactSupport :
    HasCompactSupport (deriv smoothRelativeProfile) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2))
  intro x hx
  have h : x < 1 ∨ 2 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
  rcases h with h | h
  · have he : smoothRelativeProfile =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact smoothRelativeProfile_eq_one hy.le
    rw [he.deriv_eq, deriv_const]
  · have he : smoothRelativeProfile =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact smoothRelativeProfile_eq_zero hy.le
    rw [he.deriv_eq, deriv_const]

/-- One finite positive constant bounds both actual derivatives of the same
smooth profile on the whole line. -/
theorem smoothRelativeProfile_absolute_derivative_bounds :
    ∃ D : ℝ, 0 < D ∧ (∀ s, |deriv smoothRelativeProfile s| ≤ D) ∧
      (∀ s, |deriv (deriv smoothRelativeProfile) s| ≤ D) := by
  have h₁ : ContDiff ℝ ∞ (deriv smoothRelativeProfile) :=
    (contDiff_infty_iff_deriv.mp smoothRelativeProfile_contDiff).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv smoothRelativeProfile)) :=
    (contDiff_infty_iff_deriv.mp h₁).2
  obtain ⟨A, hA⟩ := smoothRelativeProfile_deriv_hasCompactSupport.exists_bound_of_continuous
    h₁.continuous
  obtain ⟨B, hB⟩ := smoothRelativeProfile_deriv_hasCompactSupport.deriv.exists_bound_of_continuous
    h₂.continuous
  refine ⟨max 1 (max A B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro s
    simpa only [Real.norm_eq_abs] using (hA s).trans
      ((le_max_left A B).trans (le_max_right _ _))
  · intro s
    simpa only [Real.norm_eq_abs] using (hB s).trans
      ((le_max_right A B).trans (le_max_right _ _))

end RicciFlow.Analysis.Cutoff
