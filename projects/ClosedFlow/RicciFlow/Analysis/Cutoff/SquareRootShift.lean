/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical square-root shift estimates

The universal distance-barrier deficit is compensated by the derivative of
`200 * Γ * n * sqrt t` whenever `n ≥ 1`, `Γ ≥ 1`, and `D² ≤ Γ`.
The width schedule `A ≥ 41 Γ n`, `b ≥ 5 A ε` forces the transition region
outside distance `sqrt t` for `t ≤ ε²`. The shift is locally Lipschitz on
positive-time intervals. The elementary curvature comparison needs no sign
assumption on the numerator α or on ε.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Cutoff


/-- The square-root shift compensates the Calabi deficit at positive times. -/
theorem shift_derivative_bound {n Γ D t : ℝ} (hn : 1 ≤ n) (hΓ : 1 ≤ Γ)
    (hD : D ^ 2 ≤ Γ) (ht : 0 < t) :
    2 * (n - 1) * D ^ 2 / Real.sqrt t +
      (3 * (n - 1) / t) * Real.sqrt t ≤
        deriv (fun s => 200 * Γ * n * Real.sqrt s) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hd : HasDerivAt (fun s => 200 * Γ * n * Real.sqrt s)
      (100 * Γ * n / Real.sqrt t) t := by
    convert (Real.hasDerivAt_sqrt ht.ne').const_mul (200 * Γ * n) using 1
    ring
  rw [hd.deriv]
  have he : (3 * (n - 1) / t) * Real.sqrt t = 3 * (n - 1) / Real.sqrt t := by
    field_simp
    nlinarith [hsq]
  rw [he, ← add_div]
  apply div_le_div_of_nonneg_right _ hs.le
  have hn0 : 0 ≤ n - 1 := sub_nonneg.mpr hn
  have hg0 : 0 ≤ Γ := le_trans (by norm_num) hΓ
  have h1 := mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn0)
  have h2 := mul_le_mul_of_nonneg_left hΓ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hn0)
  have h3 : 0 ≤ Γ * n := mul_nonneg hg0 (le_trans (by norm_num) hn)
  nlinarith only [h1, h2, h3, hg0]

/-- The width schedule forces every nonconstant-profile point outside the base radius. -/
theorem shift_transition_radius {n Γ A ε b t d : ℝ}
    (hn : 1 ≤ n) (hΓ : 1 ≤ Γ) (hε : 0 < ε)
    (hA : 41 * Γ * n ≤ A) (hb : 5 * A * ε ≤ b)
    (htε : t ≤ ε ^ 2)
    (hd : 1 ≤ (d + 200 * Γ * n * Real.sqrt t) / b) :
    Real.sqrt t ≤ d := by
  have hgn : 1 ≤ Γ * n := by nlinarith [mul_nonneg (sub_nonneg.mpr hΓ) (sub_nonneg.mpr hn)]
  have hA0 : 0 < A := by nlinarith only [hA, hgn]
  have hb0 : 0 < b := (mul_pos (mul_pos (by norm_num) hA0) hε).trans_le hb
  have hs : Real.sqrt t ≤ ε := (Real.sqrt_le_iff).mpr ⟨hε.le, htε⟩
  have hs0 := Real.sqrt_nonneg t
  have hcoef : 200 * Γ * n + 1 ≤ 5 * A := by nlinarith only [hA, hgn]
  have h1 := mul_le_mul_of_nonneg_right hcoef hs0
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 5 * A)
  have hd' := (le_div_iff₀ hb0).mp hd
  nlinarith only [h1, h2, hb, hd']

/-- A square-root shift is locally Lipschitz at positive times; no claim is made at zero. -/
theorem sqrt_shift_locallyLipschitzOn (a : ℝ) :
    LocallyLipschitzOn (Ioi 0) (fun t => a * Real.sqrt t) := by
  apply ContDiffOn.locallyLipschitzOn (convex_Ioi 0)
  intro t ht
  exact (contDiffAt_const.mul (Real.contDiffAt_sqrt (n := 1) ht.ne')).contDiffWithinAt

/-- The first-contact curvature expression is bounded by three over time. -/
theorem first_contact_curvature_le {α ε t : ℝ}
    (hα : α ≤ 1) (ht : 0 < t) (htε : t ≤ ε ^ 2) :
    α / t + 2 * (ε ^ 2)⁻¹ ≤ 3 / t := by
  have h1 := div_le_div_of_nonneg_right hα ht.le
  have h2 : (ε ^ 2)⁻¹ ≤ t⁻¹ := inv_anti₀ ht htε
  have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)
  calc
    α / t + 2 * (ε ^ 2)⁻¹ ≤ 1 / t + 2 * t⁻¹ := add_le_add h1 h3
    _ = 3 / t := by ring


end RicciFlow.Analysis.Cutoff
