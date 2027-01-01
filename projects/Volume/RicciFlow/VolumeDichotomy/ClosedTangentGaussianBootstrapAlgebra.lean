/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coarse three-distance Gaussian bootstrap algebra

The denominator64 leaves room for using quadratic superlevel mass rather than
the sharp linear mass estimate in Bamler I, Lem_Gaussian_estimate. Constants
here are numerical and do not depend on volume or curvature radius.
-/
namespace RicciFlow.VolumeDichotomy

/-- The quadratic coercivity behind a coarse Gaussian bootstrap. The three
geometric distances obey the actual H-center transport triangle; the linear
entropy variation is absorbed by a fixed numerical square. -/
theorem coarse_gaussian_three_distance_exponent_le
    {d c u v H θ Q L : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hH : 0 ≤ H) (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4) (hQ : 0 < Q)
    (hQθ : Q * θ ≤ 1 / 4)
    (htriangle : d ≤ u + v + c + 2 * Real.sqrt (H * θ)) :
    5 * d ^ 2 / 256 - c ^ 2 / (16 * (1 - θ)) -
      (u ^ 2 + v ^ 2) / (4 * Q * θ) + L * d ≤
        (256 / 5 : ℝ) * L ^ 2 + (375 / 1024 : ℝ) * H := by
  let w := 2 * Real.sqrt (H * θ)
  have hw : 0 ≤ w := by positivity
  have hw₂ : w ^ 2 = 4 * H * θ := by
    dsimp [w]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hH hθ.le)]
    ring
  have hd₂ : d ^ 2 ≤ (u + v + c + w) ^ 2 := by
    apply (sq_le_sq₀ hd (by positivity)).mpr
    exact htriangle
  have hsum : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    nlinarith only [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
  have hgeom : d ^ 2 ≤ 5 / 4 * c ^ 2 + 15 * (u ^ 2 + v ^ 2 + 4 * H * θ) := by
    have hyoung := sq_nonneg (c / 2 - 2 * (u + v + w))
    nlinarith only [hd₂, hsum, hyoung, hw₂]
  have hden : 0 < 16 * (1 - θ) := by linarith
  have hden₁ : 16 * (1 - θ) ≤ 16 := by linarith
  have hdc : c ^ 2 / 16 ≤ c ^ 2 / (16 * (1 - θ)) :=
    div_le_div_of_nonneg_left (sq_nonneg c) hden hden₁
  have hden₂ : 0 < 4 * Q * θ := by positivity
  have hden₃ : 4 * Q * θ ≤ 1 := by nlinarith only [hQθ]
  have hduv : u ^ 2 + v ^ 2 ≤ (u ^ 2 + v ^ 2) / (4 * Q * θ) := by
    simpa only [div_one] using
      (div_le_div_of_nonneg_left (add_nonneg (sq_nonneg u) (sq_nonneg v)) hden₂ hden₃)
  have hHθ := mul_le_mul_of_nonneg_left hθ₁ hH
  nlinarith only [hgeom, hdc, hduv, hHθ, sq_nonneg c, sq_nonneg u, sq_nonneg v,
    sq_nonneg (5 * d - 512 * L)]

end RicciFlow.VolumeDichotomy
