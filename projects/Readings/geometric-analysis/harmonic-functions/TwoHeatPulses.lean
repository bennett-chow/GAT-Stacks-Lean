/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A line through the midpoint of two Euclidean heat sources

Take two equal pulses of age t at opposite points on a line through the origin.
On a unit speed line through the origin, b is the signed projection of one
source onto the line divided by 2t. The plotted function is the logarithm of
the temperature relative to its value at the midpoint.
-/

namespace RicciFlow.TwoHeatPulses

open Real

/-- Logarithmic temperature relative to the midpoint after factoring the two Gaussians. -/
noncomputable def logProfile (t b s : ℝ) : ℝ :=
  -(s ^ 2) / (4 * t) + log (cosh (b * s))

private theorem profile_derivative (t : ℝ) (b s : ℝ) :
    HasDerivAt (logProfile t b)
      (-s / (2 * t) + (sinh (b * s) * b) / cosh (b * s)) s := by
  have h := hasDerivAt_id' s
  have h₁ := ((h.pow 2).neg.div_const (4 * t))
  have h₂ := ((h.const_mul b).cosh).log (cosh_pos (b * s)).ne'
  refine (h₁.add h₂).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring

/-- The second derivative retains a square measuring the two projected slopes. -/
theorem second_derivative {t : ℝ} (ht : 0 < t) (b s : ℝ) :
    HasDerivAt (deriv (logProfile t b)) (-(1 / (2 * t)) + (b / cosh (b * s)) ^ 2) s := by
  have h := hasDerivAt_id' s
  have hm := h.const_mul b
  have hd := ((hm.sinh.mul_const b).div hm.cosh (cosh_pos (b * s)).ne')
  rw [show deriv (logProfile t b) = _ from funext (fun x => (profile_derivative t b x).deriv)]
  convert (h.neg.div_const (2 * t)).add hd using 1
  simp only [mul_one]
  have hc := cosh_pos (b * s)
  field_simp
  linear_combination -2 * t * b ^ 2 * cosh_sq_sub_sinh_sq (b * s)

/-- In particular the logarithmic profile never bends down faster than a single pulse. -/
theorem directional_bound {t : ℝ} (ht : 0 < t) (b s : ℝ) :
    -(1 / (2 * t)) ≤ deriv (deriv (logProfile t b)) s := by
  rw [(second_derivative ht b s).deriv]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- At the midpoint the entire extra term is the square of the projected slope. -/
theorem midpoint_second_derivative {t : ℝ} (ht : 0 < t) (b : ℝ) :
    deriv (deriv (logProfile t b)) 0 = -(1 / (2 * t)) + b ^ 2 := by
  simp [(second_derivative ht b 0).deriv]

end RicciFlow.TwoHeatPulses
