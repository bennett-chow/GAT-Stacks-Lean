/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # One fixed initial radius for a whole forward-control window -/
set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Pseudolocality

/-- The initial radius is fixed using the requested spatial radius, duration
and curvature tolerance. It is not changed when an individual flow exists for
a shorter time. The exponential factor is the proved local length distortion. -/
theorem exists_forward_control_radius (n : ℕ) {ε R T η : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hT : 0 < T) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ T ≤ (ε * r) ^ 2 ∧ 1 / (ε * r) ^ 2 ≤ η ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        R ≤ Real.exp (-((n : ℝ) ^ 2 * (1 / (ε * r) ^ 2) * t)) * (ε * r / 2) := by
  let ρ := 1 + T + 1 / η + 2 * Real.exp ((n : ℝ) ^ 2) * R
  have hb : 0 < 2 * Real.exp ((n : ℝ) ^ 2) * R := by positivity
  have hi : 0 < 1 / η := by positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : 1 ≤ ρ := by dsimp [ρ]; linarith
  have hρT : T ≤ ρ := by dsimp [ρ]; linarith
  have hρi : 1 / η ≤ ρ := by dsimp [ρ]; linarith
  have hρb : 2 * Real.exp ((n : ℝ) ^ 2) * R ≤ ρ := by dsimp [ρ]; linarith
  have hρsq : ρ ≤ ρ ^ 2 := by nlinarith
  have hTscale : T ≤ ρ ^ 2 := hρT.trans hρsq
  have hQη : 1 / ρ ^ 2 ≤ η := by
    apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
    have hh := (div_le_iff₀ hη).mp (hρi.trans hρsq)
    nlinarith
  have hQT : (1 / ρ ^ 2) * T ≤ 1 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one (sq_pos_of_pos hρ)).mpr hTscale
  refine ⟨ρ / ε, div_pos hρ hε, ?_⟩
  have heq : ε * (ρ / ε) = ρ := by field_simp
  rw [heq]
  refine ⟨hTscale, hQη, ?_⟩
  intro t ht
  have hQt : (1 / ρ ^ 2) * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hQT
  have hexp : Real.exp (-((n : ℝ) ^ 2)) ≤
      Real.exp (-((n : ℝ) ^ 2 * (1 / ρ ^ 2) * t)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hQt (sq_nonneg (n : ℝ))]
  have hbuffer : R ≤ Real.exp (-((n : ℝ) ^ 2)) * (ρ / 2) := by
    have hh := mul_le_mul_of_nonneg_left hρb (Real.exp_pos (-((n : ℝ) ^ 2))).le
    have he : Real.exp (-((n : ℝ) ^ 2)) * Real.exp ((n : ℝ) ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  exact hbuffer.trans (mul_le_mul_of_nonneg_right hexp (by positivity))

end RicciFlow.Pseudolocality
