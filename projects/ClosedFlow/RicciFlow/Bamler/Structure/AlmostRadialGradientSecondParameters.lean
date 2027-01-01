/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialGradientFirstParameters

/-! # Numerical parameters for the second radial gradient moment

These coefficients choose an accuracy and cutoff for first/fourth interpolation
in Bamler III after `eq_int_chi_X_small`. Actual geometric moment bounds,
band restrictions and their assembly are separate dependencies.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- The full-dimensional uniform fourth-moment coefficient, after bounding delta by one. -/
def almostRadialGradientFourthBound (n : ℕ) (ε : ℝ) : ℝ :=
  8192 * ((n : ℝ) + 4) * (4 / ε ^ 3 + 4 / ε ^ 4 + (n : ℝ) / (2 * ε ^ 3)) +
    401408 * (n : ℝ) ^ 4 / ε ^ 3

/-- The numerical fourth-moment bound is nonnegative, including epsilon zero. -/
theorem almostRadialGradientFourthBound_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ almostRadialGradientFourthBound n ε := by
  unfold almostRadialGradientFourthBound
  positivity

/-- First-moment accuracy paired with the cutoff determined by the fourth-moment bound. -/
def almostRadialGradientSecondAccuracy (n : ℕ) (ε : ℝ) : ℝ :=
  ε / (2 * (1 + 2 * almostRadialGradientFourthBound n ε / ε))

/-- The positive accuracy and cutoff absorb the first and fourth numerical contributions. -/
theorem almostRadialGradientSecondAccuracy_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let L := 1 + 2 * almostRadialGradientFourthBound n ε / ε
    0 < L ∧ 0 < almostRadialGradientSecondAccuracy n ε ∧
      almostRadialGradientSecondAccuracy n ε ≤ ε ∧
      L * almostRadialGradientSecondAccuracy n ε +
        almostRadialGradientFourthBound n ε / L ^ 2 ≤ ε := by
  let C := almostRadialGradientFourthBound n ε
  let x := 2 * C / ε
  let L := 1 + x
  have hC : 0 ≤ C := almostRadialGradientFourthBound_nonneg n hε.le
  have hx : 0 ≤ x := by positivity
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [hx]
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hd : 0 < 2 * L := by positivity
  have hη : 0 < ε / (2 * L) := div_pos hε hd
  have hηε : ε / (2 * L) ≤ ε := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hε, hL1]
  have hsq : x ≤ L ^ 2 := by
    dsimp only [L]
    nlinarith only [hx, sq_nonneg x]
  have hxC : ε / 2 * x = C := by
    dsimp only [x]
    field_simp
  have hfour : C / L ^ 2 ≤ ε / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hL)).mpr
    rw [← hxC]
    exact mul_le_mul_of_nonneg_left hsq (half_pos hε).le
  have hfirst : L * (ε / (2 * L)) = ε / 2 := by field_simp
  change 0 < L ∧ 0 < ε / (2 * L) ∧ ε / (2 * L) ≤ ε ∧
    L * (ε / (2 * L)) + C / L ^ 2 ≤ ε
  refine ⟨hL, hη, hηε, ?_⟩
  rw [hfirst]
  linarith only [hfour]

/-- The explicit common fourth-moment and first-gradient threshold, zero for epsilon<=0. -/
def almostRadialGradientSecondThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  if 0 < ε then min ((min ε (1 / 8)) ^ 2 / 2)
    (almostRadialGradientFirstThreshold n (almostRadialGradientSecondAccuracy n ε)) else 0

/-- The common threshold is positive and lies below both actual numerical caps. -/
theorem almostRadialGradientSecondThreshold_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialGradientSecondThreshold n ε ∧
      almostRadialGradientSecondThreshold n ε ≤ (min ε (1 / 8)) ^ 2 / 2 ∧
      almostRadialGradientSecondThreshold n ε ≤
        almostRadialGradientFirstThreshold n (almostRadialGradientSecondAccuracy n ε) := by
  have hη := (almostRadialGradientSecondAccuracy_spec n hε).2.1
  have hf := (almostRadialGradientFirstThreshold_spec n hη).1
  simp only [almostRadialGradientSecondThreshold, ite_eq_left hε]
  exact ⟨lt_min (by positivity) hf, min_le_left _ _, min_le_right _ _⟩

end RicciFlow.Bamler.Structure
