/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.RicciDyadicCoefficient
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalFiniteAverageRate
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciPoincareUniform

/-! Explicit finite constants for the normalized local Ricci Sobolev estimate. -/
noncomputable section
open scoped ENNReal
namespace DifferentialGeometry.Analysis
open Geometry.Riemannian.VolumeComparison

/-- The coefficient contributed by the initial local average. -/
def localRicciSobolevInitialCoeff (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (Real.exp ((n - 1 : ℕ) : ℝ) / (2 * r) ^ n))

/-- The coefficient contributed by the actual geometric series of increments. -/
def localRicciSobolevGradientCoeff (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  let q : ℝ := 2 + 4 / (n : ℝ)
  let C := 32 * 2 ^ (n - 1) * Real.exp ((n - 1 : ℕ) : ℝ) * localRicciEnlargedOverlap n 6
  let b := ENNReal.ofReal (10 * (Real.exp ((n - 1 : ℕ) : ℝ) * 8 ^ n) *
    localRicciPoincareBound n * r * Real.sqrt (Real.exp ((n - 1 : ℕ) : ℝ) / (15 * r) ^ n))
  (b ^ (q - 2) * ((2 + 2 * (1 / 4)) * ENNReal.ofReal (C * r ^ 2))) ^ (1 / q) *
    (1 - (2 : ℝ≥0∞) ^ (-2 / ((n : ℝ) + 2)))⁻¹

/-- A positive real coefficient chosen solely from dimension and radius. -/
def localRicciSobolevBound (n : ℕ) (r : ℝ) : ℝ :=
  1 + (localRicciSobolevInitialCoeff n r).toReal +
    (localRicciSobolevGradientCoeff n r).toReal

/-- The initial coefficient is finite. -/
theorem local_ricci_Sobolev_initial_ne_top (n : ℕ) (r : ℝ) :
    localRicciSobolevInitialCoeff n r ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The geometric coefficient is finite in every dimension. -/
theorem local_ricci_Sobolev_gradient_ne_top (n : ℕ) (r : ℝ) :
    localRicciSobolevGradientCoeff n r ≠ ⊤ := by
  unfold localRicciSobolevGradientCoeff
  apply ENNReal.mul_ne_top
  · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by simp only [add_sub_cancel_left]; positivity)
        ENNReal.ofReal_ne_top
    · apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
      finiteness
  · apply ENNReal.inv_ne_top.mpr
    apply (tsub_pos_iff_lt.mpr ?_).ne'
    exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))

/-- The real Sobolev coefficient is strictly positive. -/
theorem local_ricci_Sobolev_bound_pos (n : ℕ) (r : ℝ) :
    0 < localRicciSobolevBound n r := by
  unfold localRicciSobolevBound
  positivity

/-- The real coefficient controls both actual contributions simultaneously. -/
theorem local_ricci_Sobolev_coefficients_le_bound (n : ℕ) (r : ℝ) :
    localRicciSobolevInitialCoeff n r ≤ ENNReal.ofReal (localRicciSobolevBound n r) ∧
    localRicciSobolevGradientCoeff n r ≤
      ENNReal.ofReal (localRicciSobolevBound n r) := by
  have h₀ := local_ricci_Sobolev_initial_ne_top n r
  have h₁ := local_ricci_Sobolev_gradient_ne_top n r
  constructor
  · rw [← ENNReal.ofReal_toReal h₀]
    apply ENNReal.ofReal_le_ofReal
    unfold localRicciSobolevBound
    have ht := (show 0 ≤ (localRicciSobolevGradientCoeff n r).toReal from
      ENNReal.toReal_nonneg)
    linarith
  · rw [← ENNReal.ofReal_toReal h₁]
    apply ENNReal.ofReal_le_ofReal
    unfold localRicciSobolevBound
    have ht := (show 0 ≤ (localRicciSobolevInitialCoeff n r).toReal from
      ENNReal.toReal_nonneg)
    linarith
end DifferentialGeometry.Analysis
