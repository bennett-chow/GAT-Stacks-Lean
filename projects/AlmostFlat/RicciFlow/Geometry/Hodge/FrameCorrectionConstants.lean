/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-! # Numeric constants for the actual coframe correction

These are the explicit constants already proved for the same stationary
corrector and its genuine preprojection residual. They depend only on dimension,
scalar variance and normalized scalar Sobolev data, not the metric, volume,
torsion bound, fluctuation parameter or a future iterate.
-/
noncomputable section
namespace DifferentialGeometry.Geometry.Hodge.Frame

/-- Supremum constant for the actual smooth stationary one-form correction. -/
def coframeCorrectionSupConstant (dimension : ℕ) (P S κ : ℝ) : ℝ :=
  let n := (dimension : ℝ)
  let L := 16 * (P + 1) * (1 + 2 * n ^ 2)
  let Cs := 2604 * n ^ 6 + 9 * (3 * n ^ 4 + n ^ 6) * (1 + 2 * n ^ 2) +
    1944 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * L
  let Cr := 8 * (P + 1) * (1302 * n ^ 6 +
    (72 * (5 * n ^ 5 + n ^ 6) + 9 * (3 * n ^ 4 + n ^ 6)) * (1 + 2 * n ^ 2))
  let Ar := (8 / 3 : ℝ) * (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41)
  let C := max 1 (S * (1 + Ar))
  let Kr := Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
    2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
  let R₀ := Kr ^ 2 * (Cs + Cr)
  let q := 36 * (5 * n ^ 5 + n ^ 6)
  let H := 3 * (R₀ + q * L) + 3 + 4 * n ^ 2
  let Aa := (8 / 3 : ℝ) * ((40 * n + 1) + (27 / 4) * n ^ 4 * (42 * n + 5) + 9 * n ^ 6)
  let Ca := max 1 (S * (1 + Aa))
  let Ka := Real.exp (Real.log Ca / (2 * (1 - κ⁻¹)) +
    2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
  Ka * Real.sqrt (H + L)

/-- Supremum constant for the genuine preprojection residual rho, with its
ordered-tensor normalization. This is not just the projected residual R. -/
def coframeResidualSupConstant (dimension : ℕ) (P S κ : ℝ) : ℝ :=
  let n := (dimension : ℝ)
  let L := 16 * (P + 1) * (1 + 2 * n ^ 2)
  let Cs := 2604 * n ^ 6 + 9 * (3 * n ^ 4 + n ^ 6) * (1 + 2 * n ^ 2) +
    1944 * n ^ 5 * (5 * n ^ 5 + n ^ 6) * L
  let Cr := 8 * (P + 1) * (1302 * n ^ 6 +
    (72 * (5 * n ^ 5 + n ^ 6) + 9 * (3 * n ^ 4 + n ^ 6)) * (1 + 2 * n ^ 2))
  let Ar := (8 / 3 : ℝ) * (1926 * n ^ 6 + 315 * n ^ 5 + 80 * n + 41)
  let C := max 1 (S * (1 + Ar))
  let Kr := Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
    2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2))
  let R₀ := Kr ^ 2 * (Cs + Cr)
  let q := 36 * (5 * n ^ 5 + n ^ 6)
  2 * Real.sqrt (R₀ + q * L)

/-- The explicit correction constant is nonnegative, even outside its analytic domain. -/
theorem coframeCorrectionSupConstant_nonneg (dimension : ℕ) (P S κ : ℝ) :
    0 ≤ coframeCorrectionSupConstant dimension P S κ :=
  mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

/-- The explicit preprojection residual constant is always nonnegative. -/
theorem coframeResidualSupConstant_nonneg (dimension : ℕ) (P S κ : ℝ) :
    0 ≤ coframeResidualSupConstant dimension P S κ :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

end DifferentialGeometry.Geometry.Hodge.Frame
