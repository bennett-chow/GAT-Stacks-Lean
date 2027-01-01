/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Cutoff.SmoothProfileBounds

/-! # First and second derivative bounds after rescaling the actual profile -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace RicciFlow.Analysis.Cutoff

/-- Rescaling the same smooth profile supplies both derivative bounds, with
one constant chosen independently of the scalar argument. -/
theorem smoothRelativeProfile_scaled_derivative_bounds (c : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ContDiff ℝ ∞ (fun s => smoothRelativeProfile (c * s)) ∧
      (∀ s, |deriv (fun t => smoothRelativeProfile (c * t)) s| ≤ D * |c|) ∧
      (∀ s, |deriv (deriv (fun t => smoothRelativeProfile (c * t))) s| ≤ D * c ^ 2) := by
  obtain ⟨D, hD, h₁, h₂⟩ := smoothRelativeProfile_absolute_derivative_bounds
  have hd : ContDiff ℝ ∞ (deriv smoothRelativeProfile) :=
    (contDiff_infty_iff_deriv.mp smoothRelativeProfile_contDiff).2
  have he (s : ℝ) : deriv (fun t => smoothRelativeProfile (c * t)) s =
      deriv smoothRelativeProfile (c * s) * c := by
    simpa only [mul_one, Function.comp_def] using
      ((smoothRelativeProfile_contDiff.differentiable (by simp) (c * s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_mul c)).deriv
  have he₂ (s : ℝ) : deriv (deriv (fun t => smoothRelativeProfile (c * t))) s =
      deriv (deriv smoothRelativeProfile) (c * s) * c * c := by
    rw [show deriv (fun t => smoothRelativeProfile (c * t)) =
      (fun t => deriv smoothRelativeProfile (c * t) * c) from funext he]
    simpa only [mul_one, Function.comp_def] using
      (((hd.differentiable (by simp) (c * s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_mul c)).mul_const c).deriv
  refine ⟨D, hD, smoothRelativeProfile_contDiff.comp (contDiff_const.mul contDiff_id),
    fun s => ?_, fun s => ?_⟩
  · rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right (h₁ _) (abs_nonneg c)
  · rw [he₂, abs_mul, abs_mul]
    calc
      _ ≤ D * |c| * |c| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h₂ _) (abs_nonneg c)) (abs_nonneg c)
      _ = _ := by rw [mul_assoc, ← sq, sq_abs]

end RicciFlow.Analysis.Cutoff
