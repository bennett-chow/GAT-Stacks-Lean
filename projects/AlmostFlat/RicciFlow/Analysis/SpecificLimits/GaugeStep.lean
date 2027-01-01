/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Explicit scalar consequences of one torsion gauge step

These bounds consume the proved sharp tensor factors. They do not assume
the recurrence, a uniform torsion bound at future stages, or convergence.
-/

namespace Real

/-- Pointwise correction controls give a residual bound with constant 24
and the same total-torsion increment constant. Applying a projection whose
complement has norm at most two gives the contraction constant 48. -/
theorem torsion_gauge_one_step_bounds {t u K δ a₀ a₁ r : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hδK : δ ≤ K * u) (hut : u ≤ 2 * t)
    (ha₀ : a₀ ≤ t) (ha₁ : a₁ ≤ u) (hr : r ≤ K * t * u) :
    (((1 + δ) / (1 - δ) ^ 2) - 1) * a₀ + (δ * a₁ + r) / (1 - δ) ^ 2 ≤
        24 * K * t * u ∧
      ((1 + δ) / (1 - δ) ^ 2) * a₀ + (δ * a₁ + r) / (1 - δ) ^ 2 ≤
        (1 + 24 * K * u) * t := by
  have hd : 0 < 1 - δ := by linarith
  have hd2 : 0 < (1 - δ) ^ 2 := sq_pos_of_pos hd
  have hquarter : (1 / 4 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
  have hinv : ((1 - δ) ^ 2)⁻¹ ≤ 4 := by
    apply (inv_le_iff_one_le_mul₀ hd2).mpr
    nlinarith
  have hnum : 0 ≤ 3 * δ - δ ^ 2 := by nlinarith
  have hF : (1 + δ) / (1 - δ) ^ 2 - 1 =
      (3 * δ - δ ^ 2) * ((1 - δ) ^ 2)⁻¹ := by field_simp; ring
  have hF0 : 0 ≤ (1 + δ) / (1 - δ) ^ 2 - 1 := by rw [hF]; positivity
  have hFb : (1 + δ) / (1 - δ) ^ 2 - 1 ≤ 12 * δ := by
    rw [hF]
    calc
      _ ≤ (3 * δ) * 4 := mul_le_mul (by nlinarith) hinv (by positivity) (by positivity)
      _ = _ := by ring
  have hforce : (δ * a₁ + r) / (1 - δ) ^ 2 ≤ 12 * K * t * u := by
    have hsmall : δ * a₁ + r ≤ 3 * K * t * u := calc
      _ ≤ δ * u + K * t * u :=
        add_le_add (mul_le_mul_of_nonneg_left ha₁ hδ0) hr
      _ ≤ (K * u) * u + K * t * u :=
        add_le_add (mul_le_mul_of_nonneg_right hδK hu) le_rfl
      _ ≤ (K * u) * (2 * t) + K * t * u :=
        add_le_add (mul_le_mul_of_nonneg_left hut (mul_nonneg hK hu)) le_rfl
      _ = _ := by ring
    calc
      _ ≤ (3 * K * t * u) * ((1 - δ) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ ≤ (3 * K * t * u) * 4 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hres : ((1 + δ) / (1 - δ) ^ 2 - 1) * a₀ +
      (δ * a₁ + r) / (1 - δ) ^ 2 ≤ 24 * K * t * u := by
    calc
      _ ≤ (12 * δ) * t + 12 * K * t * u :=
        add_le_add ((mul_le_mul_of_nonneg_left ha₀ hF0).trans
          (mul_le_mul_of_nonneg_right hFb ht)) hforce
      _ ≤ (12 * (K * u)) * t + 12 * K * t * u := by gcongr
      _ = _ := by ring
  refine ⟨hres, ?_⟩
  nlinarith

/-- The explicit tensor bounds, followed by a complement-projection bound
of two, produce the scalar one-step inequalities with constants 48 and 24.
The projection itself and its estimate are separate analytic producers. -/
theorem torsion_gauge_projected_step_bounds {t u K δ a₀ a₁ r t' u' : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hK : 0 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hδK : δ ≤ K * u) (hut : u ≤ 2 * t)
    (ha₀ : a₀ ≤ t) (ha₁ : a₁ ≤ u) (hr : r ≤ K * t * u)
    (ht' : t' ≤ ((1 + δ) / (1 - δ) ^ 2) * a₀ + (δ * a₁ + r) / (1 - δ) ^ 2)
    (hu' : u' ≤ 2 * ((((1 + δ) / (1 - δ) ^ 2) - 1) * a₀ +
      (δ * a₁ + r) / (1 - δ) ^ 2)) :
    u' ≤ 48 * K * t * u ∧ t' ≤ (1 + 24 * K * u) * t := by
  obtain ⟨hres, htotal⟩ := torsion_gauge_one_step_bounds ht hu hK hδ0 hδ hδK hut ha₀ ha₁ hr
  exact ⟨by linarith, ht'.trans htotal⟩

end Real
