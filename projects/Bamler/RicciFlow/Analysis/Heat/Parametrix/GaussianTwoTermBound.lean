/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.GaussianDecay
import RicciFlow.Analysis.Heat.Parametrix.GaussianResidualPowers

/-!
# Pointwise bounds for two Gaussian residual terms

A bounded principal amplitude and a bounded annular amplitude yield the exact
principal time power. The annular amplitude vanishes below a fixed positive
phase. No sign condition is imposed on either amplitude.
-/

set_option autoImplicit false
noncomputable section
namespace HeatParametrix

/-- Gaussian decay absorbs the annular inverse gap, uniformly on a bounded
positive time interval, for every finite truncation order. -/
theorem exists_gaussian_two_term_bound (d : ℝ) (N : ℕ) (H : ℝ)
    {c CA CB : ℝ} (hc : 0 < c) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h S A B : ℝ, 0 < h → h ≤ H → 0 ≤ S →
      |A| ≤ CA → |B| ≤ CB → (S < c → B = 0) →
      |gaussianPhase d h S * (h ^ N * A + h⁻¹ * B)| ≤
        C * h ^ ((N : ℝ) - d / 2) := by
  obtain ⟨D, hD, hdecay⟩ := exists_rpow_mul_exp_neg_div_le
    (show 0 < c / 4 by positivity) (-1 - d / 2) ((N : ℝ) - d / 2) H
  refine ⟨(4 * Real.pi) ^ (-d / 2) * (CA + D * CB), by positivity, ?_⟩
  intro h S A B hh hH hS hA hB hzero
  have he : Real.exp (-(S / 4) / h) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hS (by norm_num))) hh.le)
  have hp : |h ^ ((N : ℝ) - d / 2) * Real.exp (-(S / 4) / h) * A| ≤
      CA * h ^ ((N : ℝ) - d / 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ h ^ ((N : ℝ) - d / 2) * Real.exp (-(S / 4) / h) * CA :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ h ^ ((N : ℝ) - d / 2) * 1 * CA := by gcongr
      _ = _ := by ring
  have ha : |h ^ (-1 - d / 2) * Real.exp (-(S / 4) / h) * B| ≤
      D * CB * h ^ ((N : ℝ) - d / 2) := by
    by_cases hSc : S < c
    · rw [hzero hSc, mul_zero, abs_zero]
      positivity
    · have hexp : Real.exp (-(S / 4) / h) ≤ Real.exp (-(c / 4) / h) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (by linarith [le_of_not_gt hSc]) hh.le
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        _ ≤ h ^ (-1 - d / 2) * Real.exp (-(c / 4) / h) * CB := by gcongr
        _ ≤ (D * h ^ ((N : ℝ) - d / 2)) * CB :=
          mul_le_mul_of_nonneg_right (hdecay h hh hH) hCB
        _ = _ := by ring
  rw [gaussianPhase_mul_two_term_rpow d S A B N hh, abs_mul,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ (4 * Real.pi) ^ (-d / 2) *
        (|h ^ ((N : ℝ) - d / 2) * Real.exp (-(S / 4) / h) * A| +
          |h ^ (-1 - d / 2) * Real.exp (-(S / 4) / h) * B|) := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (4 * Real.pi) ^ (-d / 2) *
        (CA * h ^ ((N : ℝ) - d / 2) + D * CB * h ^ ((N : ℝ) - d / 2)) := by gcongr
    _ = _ := by ring

end HeatParametrix
