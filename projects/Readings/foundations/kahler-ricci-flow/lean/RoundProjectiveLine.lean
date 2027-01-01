/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The round metric in the two charts of the complex projective line

We verify the inverse stereographic coordinates, the Euclidean speed of a
lifted path, the change of density on the overlap and the radial area integral.
The geometric interpretations of the Jacobians are given in the book.
-/

namespace RicciFlow.Geometry.RoundProjectiveLine

/-- The point in three-space parametrized by the first chart lies on the sphere. -/
-- BEGIN READER unit_sphere
theorem unit_sphere (x y : ℝ) :
    (2 * x / (1 + x ^ 2 + y ^ 2)) ^ 2 + (2 * y / (1 + x ^ 2 + y ^ 2)) ^ 2 +
    ((1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2)) ^ 2 = 1 := by
  have hd : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  field_simp
  ring
-- END READER unit_sphere

/-- Reciprocal complex coordinates give the same three real coordinates. -/
-- BEGIN READER same_point
theorem same_point {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    let u := x / (x ^ 2 + y ^ 2)
    let v := -y / (x ^ 2 + y ^ 2)
    2 * u / (1 + u ^ 2 + v ^ 2) = 2 * x / (1 + x ^ 2 + y ^ 2) ∧
    -2 * v / (1 + u ^ 2 + v ^ 2) = 2 * y / (1 + x ^ 2 + y ^ 2) ∧
    (u ^ 2 + v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2) = (1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2) := by
  dsimp only
  have hd : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  have hw : 0 < 1 + (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
-- END READER same_point

/-- Squared Euclidean speed after inverse stereographic projection. -/
-- BEGIN READER spherical_speed
theorem spherical_speed {x y : ℝ → ℝ} {a b t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) :
    let d := fun s => 1 + x s ^ 2 + y s ^ 2
    (deriv (fun s => 2 * x s / d s) t) ^ 2 +
    (deriv (fun s => 2 * y s / d s) t) ^ 2 +
    (deriv (fun s => 2 / d s - 1) t) ^ 2 =
      4 / (d t) ^ 2 * (a ^ 2 + b ^ 2) := by
  intro d
  have hpos : 0 < d t := by unfold d; positivity
  have hd : HasDerivAt d _ t := ((hx.fun_pow 2).const_add 1).fun_add (hy.fun_pow 2)
  rw [((hx.const_mul 2).fun_div hd hpos.ne').deriv,
      ((hy.const_mul 2).fun_div hd hpos.ne').deriv,
      ((((hasDerivAt_const t (2 : ℝ)).fun_div hd hpos.ne')).sub_const 1).deriv]
  unfold d at *
  field_simp
  ring
-- END READER spherical_speed

/-- The area density times the Jacobian of complex inversion. -/
-- BEGIN READER reciprocal_density
theorem reciprocal_density {r : ℝ} (hr : 0 < r) :
    4 / (1 + (1 / r) ^ 2) ^ 2 * (1 / r ^ 4) = 4 / (1 + r ^ 2) ^ 2 := by
  have hd : 0 < 1 + r ^ 2 := by positivity
  have he : 0 < 1 + (1 / r) ^ 2 := by positivity
  field_simp
  ring
-- END READER reciprocal_density

/-- The radial integral of the area density divided by the area of the sphere. -/
-- BEGIN READER area_fraction
theorem area_fraction (r : ℝ) :
    (∫ u in (0 : ℝ)..r, 2 * u / (1 + u ^ 2) ^ 2) = r ^ 2 / (1 + r ^ 2) := by
  have hd (u : ℝ) : 0 < 1 + u ^ 2 := by positivity
  have hc : Continuous (fun u : ℝ => 2 * u / (1 + u ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id').div
      ((continuous_const.add (continuous_id'.pow 2)).pow 2)
      (fun u => pow_ne_zero 2 (hd u).ne')
  have hf (u : ℝ) :
      HasDerivAt (fun s : ℝ => s ^ 2 / (1 + s ^ 2)) (2 * u / (1 + u ^ 2) ^ 2) u := by
    have h := (hasDerivAt_id' u).fun_pow 2
    convert h.fun_div (h.const_add 1) (hd u).ne' using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u)
    (hc.intervalIntegrable _ _)]
  simp
-- END READER area_fraction

/-- The two disks ending at a common latitude account for the whole area. -/
-- BEGIN READER opposite_caps
theorem opposite_caps {r : ℝ} (hr : 0 < r) :
    r ^ 2 / (1 + r ^ 2) + (1 / r) ^ 2 / (1 + (1 / r) ^ 2) = 1 := by
  have hd : 0 < 1 + r ^ 2 := by positivity
  have he : 0 < 1 + (1 / r) ^ 2 := by positivity
  field_simp
  ring
-- END READER opposite_caps

end RicciFlow.Geometry.RoundProjectiveLine
