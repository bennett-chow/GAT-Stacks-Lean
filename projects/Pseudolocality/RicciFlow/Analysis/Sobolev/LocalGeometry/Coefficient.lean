/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.Constant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact geometric Sobolev coefficient normalization -/
noncomputable section
namespace RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic

/-- Dimension-only coefficient before absorbing the finite-time mass term. -/
def localSobolevBaseConstant (n d : ℕ) : ℝ :=
  16 * 144 * 2 ^ ((2 * (d : ℝ) / (d - 2)) * (1 + 2 / (d : ℝ))) *
    (2 ^ ((d : ℝ) / 2 + 1) * 2 ^ localLiYauConstant n * Real.exp (1 / 2)) ^ (2 / (d : ℝ))

/-- The explicit base coefficient is strictly positive. -/
theorem localSobolevBaseConstant_pos (n d : ℕ) : 0 < localSobolevBaseConstant n d := by
  unfold localSobolevBaseConstant
  positivity

/-- The heat coefficient has exactly the required radius-squared and original
volume normalization, with no total cap volume. -/
theorem local_sobolev_coefficient_identity (n d : ℕ) (hd : 2 < d)
    {κ r V : ℝ} (hr : 0 < r) (hV : 0 < V) :
    16 * 2 ^ ((2 * ((d : ℝ) / 2) / ((d : ℝ) / 2 - 1)) * (1 + ((d : ℝ) / 2)⁻¹)) *
      (2 ^ ((d : ℝ) / 2 + 1) *
        (2 ^ localLiYauConstant n * Real.exp (1 / 2) *
          (Real.exp (Real.sqrt κ * ((n : ℝ) - 1) * (5 * r / 2)) * (12 * r) ^ d / V))) ^
            ((d : ℝ) / 2)⁻¹ =
      localSobolevBaseConstant n d *
        Real.exp ((5 * ((n : ℝ) - 1) / d) * Real.sqrt κ * r) * r ^ 2 / V ^ (2 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdn : (d : ℝ) ≠ 0 := hd0.ne'
  have he : ((d : ℝ) / 2)⁻¹ = 2 / (d : ℝ) := by field_simp
  have hq : 2 * ((d : ℝ) / 2) / ((d : ℝ) / 2 - 1) = 2 * (d : ℝ) / (d - 2) := by
    field_simp
  rw [he, hq]
  have hprod : 2 ^ ((d : ℝ) / 2 + 1) *
      (2 ^ localLiYauConstant n * Real.exp (1 / 2) *
        (Real.exp (Real.sqrt κ * ((n : ℝ) - 1) * (5 * r / 2)) * (12 * r) ^ d / V)) =
      (2 ^ ((d : ℝ) / 2 + 1) * 2 ^ localLiYauConstant n * Real.exp (1 / 2)) *
        Real.exp (Real.sqrt κ * ((n : ℝ) - 1) * (5 * r / 2)) * (12 * r) ^ d / V := by
    ring
  rw [hprod, Real.div_rpow (by positivity) hV.le,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    ← Real.rpow_natCast_mul (by positivity)]
  rw [show (d : ℝ) * (2 / (d : ℝ)) = 2 by field_simp, Real.rpow_two]
  have hexp : (Real.sqrt κ * ((n : ℝ) - 1) * (5 * r / 2)) * (2 / (d : ℝ)) =
      (5 * ((n : ℝ) - 1) / d) * Real.sqrt κ * r := by ring
  rw [hexp]
  unfold localSobolevBaseConstant
  ring

end RicciFlow.Analysis.Sobolev
