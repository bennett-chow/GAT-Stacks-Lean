/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Iteration

/-! # Volume and parabolic-scale normalization of the actual exponent step -/
open scoped NNReal
namespace RicciFlow.Analysis.Parabolic

/-- Normalize an actual cylinder-moment gain by its positive volume scale and
positive parabolic scale. The Sobolev and energy factors remain explicit, so
geometric scale cancellation can be checked before numerical iteration. -/
theorem normalized_cylinder_exponent_gain
    {M M' S K N R γ : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hN : 0 < N) (hR : 0 < R)
    (hstep : M' ≤ S * (K * M) ^ γ) :
    M' / N ≤ (S * N ^ (γ - 1) / R ^ γ) * ((R * K) * (M / N)) ^ γ := by
  have hNpow : N ^ γ ≠ 0 := (Real.rpow_pos_of_pos hN γ).ne'
  have hRpow : R ^ γ ≠ 0 := (Real.rpow_pos_of_pos hR γ).ne'
  calc
    _ ≤ S * (K * M) ^ γ / N := div_le_div_of_nonneg_right hstep hN.le
    _ = _ := by
      rw [Real.rpow_sub hN, Real.rpow_one]
      rw [Real.mul_rpow hK hM,
        Real.mul_rpow (mul_nonneg hR.le hK) (div_nonneg hM hN.le),
        Real.mul_rpow hR.le hK, Real.div_rpow hM hN.le]
      field_simp [hN.ne', hNpow, hRpow]

/-- The normalized moment step gives the precise normalized root estimate
used by Moser iteration, including zero moments and zero coefficients. -/
theorem normalized_cylinder_root_gain
    {M M' S K N R γ p : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hN : 0 < N) (hR : 0 < R) (hγ : 0 < γ) (hp : 0 < p)
    (hstep : M' ≤ S * (K * M) ^ γ) :
    (M' / N) ^ (1 / (γ * p)) ≤
      (S * N ^ (γ - 1) / R ^ γ) ^ (1 / (γ * p)) *
        (R * K) ^ (1 / p) * (M / N) ^ (1 / p) := by
  exact DifferentialGeometry.Analysis.Parabolic.Moser.normalized_exponent_gain_step
    (div_nonneg hM hN.le) (div_nonneg hM' hN.le)
    (div_nonneg (mul_nonneg hS (Real.rpow_nonneg hN.le _))
      (Real.rpow_nonneg hR.le _)) (mul_nonneg hR.le hK) hγ hp
    (normalized_cylinder_exponent_gain hM hK hN hR hstep)

/-- The original parabolic normalization cancels both radius and volume
powers exactly. Here R is the squared radius and V is the actual reference
ball volume; the exponent parameter may be any real number. -/
theorem sobolev_parabolic_scale_cancellation
    {C R V α : ℝ} (hR : 0 < R) (hV : 0 < V) :
    ((C * R / V ^ α) * (R * V) ^ α) / R ^ (1 + α) = C := by
  rw [Real.mul_rpow hR.le hV.le, Real.rpow_add hR, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hV α).ne', (Real.rpow_pos_of_pos hR α).ne', hR.ne']

end RicciFlow.Analysis.Parabolic
