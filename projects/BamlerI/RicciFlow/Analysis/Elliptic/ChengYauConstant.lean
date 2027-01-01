/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.AffineCutoffProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Dimension-only normalization of the local harmonic gradient constant -/
noncomputable section
open DifferentialGeometry.Analysis.CutoffProfile
namespace RicciFlow.Analysis.Elliptic

/-- The positive local harmonic gradient constant uses only dimension and
the one fixed smooth cutoff profile. -/
def localHarmonicGradientConstant (d : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) * (2 + 5 * (d : ℝ) * derivBound +
    4 * ((d : ℝ) + 2) * Classical.choose exists_deriv_sq))

/-- The dimension-only coefficient is strictly positive in positive dimension. -/
theorem localHarmonicGradientConstant_pos {d : ℕ} (hd : 0 < d) :
    0 < localHarmonicGradientConstant d := by
  have hC := derivBound_nonneg
  have hA := (Classical.choose_spec exists_deriv_sq).1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold localHarmonicGradientConstant
  positivity

/-- Absorb the curvature-radius cross term into kappa plus inverse radius
squared, with a coefficient depending only on dimension and the fixed profile. -/
theorem cheng_yau_coefficient_bound {n C A κ r : ℝ}
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hA : 0 ≤ A) (hκ : 0 ≤ κ) :
    n * (2 * κ + ((2 / r) * C * (2 * (n - 1) / r + (n - 1) * Real.sqrt κ) +
      (2 / r) ^ 2 * C) + (n + 2) * ((2 / r) ^ 2 * A)) ≤
    n * (2 + 5 * n * C + 4 * (n + 2) * A) * (κ + (r⁻¹) ^ 2) := by
  let v := r⁻¹
  let H := κ + v ^ 2
  have hH : 0 ≤ H := add_nonneg hκ (sq_nonneg v)
  have hκH : κ ≤ H := le_add_of_nonneg_right (sq_nonneg v)
  have hvH : v ^ 2 ≤ H := le_add_of_nonneg_left hκ
  have hy : 2 * Real.sqrt κ * v ≤ H := by
    have hs := Real.sq_sqrt hκ
    have hsq := sq_nonneg (Real.sqrt κ - v)
    dsimp only [H]
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hκH (by norm_num : (0 : ℝ) ≤ 2)
  have h₂ := mul_le_mul_of_nonneg_left hvH (by positivity : 0 ≤ 4 * n * C)
  have h₃ : (n - 1) * C * (2 * Real.sqrt κ * v) ≤ n * C * H := by
    calc
      _ ≤ (n - 1) * C * H :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg (sub_nonneg.mpr hn) hC)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : n - 1 ≤ n) hC) hH
  have h₄ := mul_le_mul_of_nonneg_left hvH (by positivity : 0 ≤ 4 * (n + 2) * A)
  have hsum := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
  have hh := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ n)
  convert hh using 1 <;> dsimp only [v, H] <;> ring

end RicciFlow.Analysis.Elliptic
