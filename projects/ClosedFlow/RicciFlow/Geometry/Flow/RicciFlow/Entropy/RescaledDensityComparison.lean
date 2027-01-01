/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing rescaled exponential densities -/

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

/-- The exact ratio of two positive Gaussian normalization factors. -/
theorem perelmanDensityPrefactor_change_scale (n : ℕ) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) :
    perelmanDensityPrefactor n σ = (τ / σ) ^ ((n : ℝ) / 2) * perelmanDensityPrefactor n τ := by
  rw [← Real.exp_log (prefactor_pos n hσ), ← Real.exp_log (prefactor_pos n hτ),
    log_prefactor n hσ, log_prefactor n hτ, Real.rpow_def_of_pos (div_pos hτ hσ),
    ← Real.exp_add, Real.log_div hτ.ne' hσ.ne',
    Real.log_mul (by positivity : (4 : ℝ) * Real.pi ≠ 0) hσ.ne',
    Real.log_mul (by positivity : (4 : ℝ) * Real.pi ≠ 0) hτ.ne']
  congr 1
  ring

/-- A lower potential bound controls the rescaled density whenever the
scale ratio lies in `[1,A]` and the entropy anchor is nonpositive. The
anchor is retained in the test; its sign gives the comparison. -/
theorem perelmanDensity_rescaled_le {X : Type*} (n : ℕ) {σ τ A B W : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (h₁ : 1 ≤ τ / σ) (hA : τ / σ ≤ A)
    (hB : 0 ≤ B) (hW : W ≤ 0) {f : X → ℝ} (hf : ∀ x, -B ≤ f x) (x : X) :
    perelmanDensity n σ (fun y => τ * (f y - W) / σ) x ≤
      (A ^ ((n : ℝ) / 2) * Real.exp ((A - 1) * B)) * perelmanDensity n τ f x := by
  have ha : 0 ≤ τ / σ := (div_pos hτ hσ).le
  have he : -(τ * (f x - W) / σ) ≤ (A - 1) * B - f x := by
    have h₀ := mul_le_mul_of_nonneg_left (neg_le.mpr (hf x)) (sub_nonneg.mpr h₁)
    have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_right hA 1) hB
    have h₃ := mul_nonpos_of_nonneg_of_nonpos ha hW
    simp only [div_eq_mul_inv] at h₀ h₂ h₃ ⊢
    nlinarith only [h₀, h₂, h₃]
  have hexp : Real.exp (-(τ * (f x - W) / σ)) ≤
      Real.exp ((A - 1) * B) * Real.exp (-f x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr he
  have hpow := Real.rpow_le_rpow ha hA (by positivity : 0 ≤ (n : ℝ) / 2)
  unfold perelmanDensity
  rw [perelmanDensityPrefactor_change_scale n hσ hτ]
  calc
    _ ≤ (A ^ ((n : ℝ) / 2) * perelmanDensityPrefactor n τ) *
        (Real.exp ((A - 1) * B) * Real.exp (-f x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpow (prefactor_pos n hτ).le) hexp
        (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (ha.trans hA) _) (prefactor_pos n hτ).le)
    _ = _ := by ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
