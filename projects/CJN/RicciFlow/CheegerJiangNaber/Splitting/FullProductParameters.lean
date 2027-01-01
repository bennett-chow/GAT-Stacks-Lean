/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Explicit positive geometric parameters for the full coordinate-product construction.
-/

noncomputable section
namespace CheegerJiangNaber
/-- Squared error for the full original-coordinate correction. -/
def fullCoordinateSquaredError (k : ℕ) (η ε ζ ρ : ℝ) : ℝ :=
  (k : ℝ) * (18 * ε + 38 * η + 8 * ζ + 20 * ρ) + 4 * ((k : ℝ) * (ζ + 2 * ρ)) ^ 2
/-- Coverage error including the actual zero-time return drift. -/
def fullCoordinateCoverageError (k : ℕ) (η ε ζ ρ : ℝ) : ℝ :=
  (k : ℝ) * (ζ + 2 * ρ) +
    Real.sqrt ((k : ℝ) * (18 * ε + 38 * η + 8 * ζ + 20 * ρ) +
      fullCoordinateSquaredError k η ε ζ ρ) + (k : ℝ) * ρ +
    Real.sqrt (fullCoordinateSquaredError k η ε ζ ρ)

/-- The normalized coordinate window depends only on rank. -/
def fullCoordinateModelWidth (k : ℕ) : ℝ := 1 / (4096 * ((k : ℝ) + 1) ^ 2)
/-- One positive scalar selects every error before the geometry. -/
def fullCoordinateParameter (k : ℕ) (θ : ℝ) : ℝ :=
  min (fullCoordinateModelWidth k / (4096 * ((k : ℝ) + 1)))
    (θ * fullCoordinateModelWidth k / (16384 * ((k : ℝ) + 1)))
/-- Explicit choices satisfy all rank-dependent full-product buffers and
the requested relative GH error. -/
theorem fullCoordinateParameter_bounds (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    let w := fullCoordinateModelWidth k
    let s := fullCoordinateParameter k θ
    0 < w ∧ 0 < s ∧ s ^ 2 ≤ 1 / 2 ∧ s ^ 2 ≤ w / 64 ∧
      Real.sqrt (fullCoordinateSquaredError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2)) +
        2 * s ^ 2 ≤ w / 64 ∧
      w / 64 + fullCoordinateCoverageError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2) + s ^ 2 +
        Real.sqrt (fullCoordinateSquaredError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2)) ≤ w / 8 ∧
      2 * fullCoordinateCoverageError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2) +
        9 * Real.sqrt (fullCoordinateSquaredError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2)) / 2 +
        12 * s ^ 2 ≤ θ * w / 64 := by
  let w := fullCoordinateModelWidth k
  let s := fullCoordinateParameter k θ
  let K := (k : ℝ) + 1
  have hK : 1 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hK0 : 0 < K := by linarith
  have hw : 0 < w := by dsimp only [w, fullCoordinateModelWidth]; positivity
  have hw1 : w ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 4096 * ((k : ℝ) + 1) ^ 2)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hs : 0 < s := by dsimp only [s, fullCoordinateParameter]; positivity
  have hsa : s ≤ w / (4096 * K) := min_le_left _ _
  have hsb : s ≤ θ * w / (16384 * K) := min_le_right _ _
  have hsa' : K * s ≤ w / 4096 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4096 * K)).mp hsa
    nlinarith only [hh]
  have hsb' : K * s ≤ θ * w / 16384 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16384 * K)).mp hsb
    nlinarith only [hh]
  have hsK : s ≤ K * s := by nlinarith only [mul_le_mul_of_nonneg_right hK hs.le]
  have hs1 : s ≤ 1 := by linarith only [hsK, hsa', hw1]
  have hs2 : s ^ 2 ≤ s := by nlinarith only [hs.le, hs1]
  have hs4 : (s ^ 2) ^ 2 ≤ s ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right (hs2.trans hs1) (sq_nonneg s)
    nlinarith only [hh]
  have hkK : (k : ℝ) ≤ K := by dsimp only [K]; linarith
  have hkK2 : (k : ℝ) ≤ K ^ 2 := by dsimp only [K]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hkSq : (k : ℝ) ^ 2 ≤ K ^ 2 := by dsimp only [K]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let C := fullCoordinateSquaredError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2)
  have hC0 : 0 ≤ C := by dsimp only [C, fullCoordinateSquaredError]; positivity
  have hCeq : C = 84 * (k : ℝ) * s ^ 2 + 36 * (k : ℝ) ^ 2 * (s ^ 2) ^ 2 := by
    dsimp only [C, fullCoordinateSquaredError]
    ring
  have hCbound : C ≤ 120 * K ^ 2 * s ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hkK2 (sq_nonneg s)
    have h₂ := mul_le_mul hkSq hs4 (sq_nonneg _) (sq_nonneg _)
    nlinarith only [hCeq, h₁, h₂]
  have hd : Real.sqrt C ≤ 11 * K * s := by
    have h₁ := Real.sq_sqrt hC0
    have h₂ := Real.sqrt_nonneg C
    have h₃ : 0 ≤ 11 * K * s := by positivity
    nlinarith only [hCbound, h₁, h₂, h₃, sq_nonneg (K * s)]
  have hA0 : 0 ≤ 84 * (k : ℝ) * s ^ 2 + C := by positivity
  have hA : Real.sqrt (84 * (k : ℝ) * s ^ 2 + C) ≤ 15 * K * s := by
    have h₁ := Real.sq_sqrt hA0
    have h₂ := Real.sqrt_nonneg (84 * (k : ℝ) * s ^ 2 + C)
    have h₃ : 0 ≤ 15 * K * s := by positivity
    have h₄ := mul_le_mul_of_nonneg_right hkK2 (sq_nonneg s)
    nlinarith only [hCbound, h₁, h₂, h₃, h₄, sq_nonneg (K * s)]
  have he : fullCoordinateCoverageError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2) ≤ 30 * K * s := by
    have hterm := mul_le_mul hkK hs2 (sq_nonneg s) hK0.le
    have heq : fullCoordinateCoverageError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2) =
        4 * (k : ℝ) * s ^ 2 + Real.sqrt (84 * (k : ℝ) * s ^ 2 + C) + Real.sqrt C := by
      unfold fullCoordinateCoverageError
      have harg : (k : ℝ) * (18 * s ^ 2 + 38 * s ^ 2 + 8 * s ^ 2 + 20 * s ^ 2) +
          fullCoordinateSquaredError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2) =
          84 * (k : ℝ) * s ^ 2 + C := by dsimp only [C]; ring
      rw [harg]
      ring
    rw [heq]
    nlinarith only [hterm, hd, hA]
  refine ⟨hw, hs, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hs2, hsK, hsa', hw1]
  · linarith only [hs2, hsK, hsa', hw.le]
  · change Real.sqrt C + 2 * s ^ 2 ≤ _
    linarith only [hd, hs2, hsK, hsa', hw.le]
  · change w / 64 + fullCoordinateCoverageError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2) +
      s ^ 2 + Real.sqrt C ≤ _
    linarith only [he, hd, hs2, hsK, hsa', hw.le]
  · change 2 * fullCoordinateCoverageError k (s ^ 2) (s ^ 2) (s ^ 2) (s ^ 2) +
      9 * Real.sqrt C / 2 + 12 * s ^ 2 ≤ _
    nlinarith only [he, hd, hs2, hsK, hsb', mul_pos hθ hw]
end CheegerJiangNaber
