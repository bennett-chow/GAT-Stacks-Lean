/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Integration.SquareMassInterpolation
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact summation of interpolated dyadic mass and pointwise bounds. -/
noncomputable section
open scoped ENNReal
namespace ENNReal

/-- Natural powers commute with real powers, including zero and infinity. -/
theorem pow_rpow_comm (x : ℝ≥0∞) (j : ℕ) (q : ℝ) :
    (x ^ j) ^ q = (x ^ q) ^ j := by
  rw [← rpow_natCast, ← rpow_mul, mul_comm, rpow_mul, rpow_natCast]

/-- The Lq interpolation bound for a geometric pointwise envelope and quadratic
mass decay is itself exactly geometric. No finiteness assumptions are needed. -/
theorem dyadic_interpolation_term (A B σ τ : ℝ≥0∞) {q : ℝ} (hq : 2 ≤ q) (j : ℕ) :
    ((B * σ ^ j) ^ (q - 2) * (2 * (A * τ ^ j) + 2 * (A * τ ^ (j + 1)))) ^ (1 / q) =
      (B ^ (q - 2) * (2 * A + 2 * A * τ)) ^ (1 / q) *
        ((σ ^ (q - 2) * τ) ^ (1 / q)) ^ j := by
  have hq0 : 0 ≤ 1 / q := by positivity
  have hq2 : 0 ≤ q - 2 := sub_nonneg.mpr hq
  rw [mul_rpow_of_nonneg _ _ hq2, pow_rpow_comm, pow_succ]
  have he : 2 * (A * τ ^ j) + 2 * (A * (τ ^ j * τ)) =
      (2 * A + 2 * A * τ) * τ ^ j := by ring
  rw [he]
  have he' : B ^ (q - 2) * (σ ^ (q - 2)) ^ j * ((2 * A + 2 * A * τ) * τ ^ j) =
      (B ^ (q - 2) * (2 * A + 2 * A * τ)) * (σ ^ (q - 2) * τ) ^ j := by
    rw [mul_pow]
    ring
  rw [he', mul_rpow_of_nonneg _ _ hq0, pow_rpow_comm]

/-- Exact geometric-series constant for the actual interpolation terms. -/
theorem tsum_dyadic_interpolation (A B σ τ : ℝ≥0∞) {q : ℝ} (hq : 2 ≤ q) :
    (∑' j : ℕ, ((B * σ ^ j) ^ (q - 2) *
      (2 * (A * τ ^ j) + 2 * (A * τ ^ (j + 1)))) ^ (1 / q)) =
    (B ^ (q - 2) * (2 * A + 2 * A * τ)) ^ (1 / q) *
      (1 - (σ ^ (q - 2) * τ) ^ (1 / q))⁻¹ := by
  simp_rw [dyadic_interpolation_term A B σ τ hq]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
end ENNReal
