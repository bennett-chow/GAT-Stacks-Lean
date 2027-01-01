import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cut time and limiting radial mass on the round shrinking three-sphere

For a marked sphere with remaining lifetime `b`, backward time `τ`, and initial
speed `r`, the central angle traversed by the reduced-length ray is
`r * arctan (sqrt (τ / b))`. The ray is in the open minimizing ball precisely
while this angle is less than `π`. We calculate the cut threshold and the limiting
radial integral after the geometric ray and Jacobian calculations.
-/

open Real MeasureTheory

namespace RicciFlow.ReducedVolume

/-- A ray of initial speed greater than two is strictly before its first antipode
exactly up to this backward time. -/
theorem roundRay_beforeCut_iff {b τ r : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) (hr : 2 < r) :
    r * arctan (sqrt (τ / b)) < π ↔ τ < b * tan (π / r) ^ 2 := by
  have hr₀ : 0 < r := by linarith
  have hq₀ : 0 < π / r := div_pos pi_pos hr₀
  have hq : π / r < π / 2 := (div_lt_div_iff_of_pos_left pi_pos hr₀ (by norm_num)).mpr hr
  have hinv := arctan_tan (show -(π / 2) < π / r by linarith [pi_pos]) hq
  calc
    r * arctan (sqrt (τ / b)) < π ↔ arctan (sqrt (τ / b)) < π / r := by
      rw [lt_div_iff₀ hr₀, mul_comm]
    _ ↔ sqrt (τ / b) < tan (π / r) := by
      simpa only [hinv] using (arctan_lt_arctan_iff (x := sqrt (τ / b)) (y := tan (π / r)))
    _ ↔ τ / b < tan (π / r) ^ 2 :=
      sqrt_lt (div_nonneg hτ hb.le) (tan_pos_of_pos_of_lt_pi_div_two hq₀ hq).le
    _ ↔ τ < b * tan (π / r) ^ 2 := by rw [div_lt_iff₀ hb, mul_comm]

/-- At speed at most two the ray stays strictly short of the antipode at every
finite backward time, including the threshold speed two. -/
theorem roundRay_beforeCut_of_speed_le_two {x r : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hr₂ : r ≤ 2) :
    0 ≤ r * arctan x ∧ r * arctan x < π := by
  have hangle : 0 ≤ arctan x := arctan_nonneg.mpr hx
  refine ⟨mul_nonneg hr hangle, ?_⟩
  calc
    r * arctan x ≤ 2 * arctan x := mul_le_mul_of_nonneg_right hr₂ hangle
    _ < π := by linarith [arctan_lt_pi_div_two x]

/-- Integrating the limiting radial density over the entire surviving radius
interval gives the asymptotic reduced volume of the round model. -/
theorem roundRay_limiting_radial_integral :
    (∫ r in (0 : ℝ)..2, 4 / sqrt π * r ^ 2 * (π / 2) ^ 3 * exp (-(3 / 2)) *
      sinc (π / 2 * r) ^ 2) = 2 * sqrt π * exp (-(3 / 2)) := by
  have hc : π / 2 ≠ 0 := ne_of_gt (half_pos pi_pos)
  have hs : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hsquare := sq_sqrt pi_nonneg
  have hpoint (r : ℝ) :
      4 / sqrt π * r ^ 2 * (π / 2) ^ 3 * exp (-(3 / 2)) * sinc (π / 2 * r) ^ 2 =
        (2 * sqrt π * exp (-(3 / 2))) * sin (π / 2 * r) ^ 2 := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [sinc_of_ne_zero (mul_ne_zero hc hr)]
      field_simp
      linear_combination -(4 * sin (r * π / 2) ^ 2) * hsquare
  have hint : (∫ r in (0 : ℝ)..2, sin (π / 2 * r) ^ 2) = 1 := by
    have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2)
      (fun x : ℝ => sin x ^ 2) hc
    rw [mul_zero, div_mul_cancel₀ _ two_ne_zero, integral_sin_sq] at hsub
    simpa [smul_eq_mul, sin_pi, sin_zero, hc] using hsub
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, hint, mul_one]

end RicciFlow.ReducedVolume
