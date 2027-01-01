/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Cutoff

/-! # Exact dyadic spatial and temporal cutoff costs -/
noncomputable section
open DifferentialGeometry.Analysis.Parabolic.Moser
open DifferentialGeometry.Analysis.Parabolic.Energy
namespace RicciFlow.Analysis.Parabolic

/-- The actual inverse squared gap of the decreasing dyadic radii has a
uniform geometric bound, retaining the original radius gap. -/
theorem dyadic_radius_gap_cost {r R : ℝ} (k : ℕ) :
    (moserUpperTimeLevel r R k - moserUpperTimeLevel r R (k + 1))⁻¹ ^ 2 ≤
      (4 / (R - r) ^ 2) * 16 ^ k := by
  rw [moserUpperTimeLevel_sub_succ, moserUpperTimeWidth_inv]
  have he : ((2 : ℝ) ^ (k + 1) / (R - r)) ^ 2 =
      (4 / (R - r) ^ 2) * 4 ^ k := by
    rw [div_pow, ← pow_mul, Nat.mul_comm (k + 1) 2, pow_mul]
    norm_num
    rw [pow_succ]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by positivity)

/-- The actual inverse time gap of the increasing dyadic bottoms has a
uniform geometric bound, retaining the original time gap. -/
theorem dyadic_time_gap_cost {a c : ℝ} (hac : a < c) (k : ℕ) :
    timeCutoffDerivConstant /
        (moserTimeLevel a c (k + 1) - moserTimeLevel a c k) ≤
      (2 * timeCutoffDerivConstant / (c - a)) * 16 ^ k := by
  rw [moserTimeLevel_succ_sub, div_eq_mul_inv, moserTimeWidth_inv, pow_succ]
  calc
    _ = (2 * timeCutoffDerivConstant / (c - a)) * 2 ^ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
      (div_nonneg (mul_nonneg (by norm_num) timeCutoffDerivConstant_nonneg)
        (sub_pos.mpr hac).le)

/-- The combined spatial and temporal costs in the actual ball-cylinder
energy step obey one geometric bound for the same dyadic cylinder sequence. -/
theorem dyadic_cylinder_cutoff_cost {a c r R C : ℝ}
    (hac : a < c) (hC : 0 ≤ C) (k : ℕ) :
    2 * (C * (moserUpperTimeLevel r R k - moserUpperTimeLevel r R (k + 1))⁻¹ ^ 2 +
      timeCutoffDerivConstant / (moserTimeLevel a c (k + 1) - moserTimeLevel a c k)) ≤
    (2 * (4 * C / (R - r) ^ 2 + 2 * timeCutoffDerivConstant / (c - a))) * 16 ^ k := by
  have hs := mul_le_mul_of_nonneg_left (dyadic_radius_gap_cost (r := r) (R := R) k) hC
  have ht := dyadic_time_gap_cost hac k
  calc
    _ ≤ 2 * (C * ((4 / (R - r) ^ 2) * 16 ^ k) +
      (2 * timeCutoffDerivConstant / (c - a)) * 16 ^ k) := by linarith
    _ = _ := by ring

end RicciFlow.Analysis.Parabolic
