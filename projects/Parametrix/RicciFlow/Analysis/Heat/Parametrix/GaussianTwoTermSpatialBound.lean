/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianTwoTermBound

/-! # The residual power bound retains a spatial Gaussian at width eight -/
set_option autoImplicit false
noncomputable section
namespace HeatParametrix

/-- Splitting the phase exactly in half separates the Gaussian retained after
the annular inverse-gap term is absorbed. -/
theorem gaussianPhase_half_phase (d h S : ℝ) :
    gaussianPhase d h S = gaussianPhase d h (S / 2) * Real.exp (-S / (8 * h)) := by
  unfold gaussianPhase
  simp only [mul_assoc]
  rw [← Real.exp_add]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The two original signed residual amplitudes have the exact principal time
power and retain an actual spatial Gaussian after one fixed width loss. -/
theorem exists_gaussian_two_term_spatial_bound (d : ℝ) (N : ℕ) (H : ℝ)
    {c CA CB : ℝ} (hc : 0 < c) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h S A B : ℝ, 0 < h → h ≤ H → 0 ≤ S →
      |A| ≤ CA → |B| ≤ CB → (S < c → B = 0) →
      |gaussianPhase d h S * (h ^ N * A + h⁻¹ * B)| ≤
        C * h ^ ((N : ℝ) - d / 2) * Real.exp (-S / (8 * h)) := by
  obtain ⟨C, hC, hb⟩ := exists_gaussian_two_term_bound d N H
    (show 0 < c / 2 by positivity) hCA hCB
  refine ⟨C, hC, fun h S A B hh hH hS hA hB hz => ?_⟩
  have hhalf := hb h (S / 2) A B hh hH (by positivity) hA hB
    (fun hSc => hz (by linarith))
  rw [gaussianPhase_half_phase d h S]
  calc
    _ = |gaussianPhase d h (S / 2) * (h ^ N * A + h⁻¹ * B)| *
        Real.exp (-S / (8 * h)) := by
      rw [mul_right_comm, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le

end HeatParametrix
