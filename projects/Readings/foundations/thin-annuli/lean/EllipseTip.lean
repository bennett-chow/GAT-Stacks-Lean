/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # Turning in the tip of a thin flat annulus -/

noncomputable section
open MeasureTheory Set Real

namespace RicciFlow.Geometry.EllipseTip

/-- Parametrize the right half of the ellipse by the slope parameter x = tan θ. -/
def tip (L a x : ℝ) : ℝ × ℝ :=
  (L / Real.sqrt (1 + x ^ 2), a * x / Real.sqrt (1 + x ^ 2))

/-- Tangent angle measured to the left of the upward vertical. -/
def angle (L a x : ℝ) : ℝ := Real.arctan ((L / a) * x)

/-- Euclidean speed in the slope parameter. -/
def speed (L a x : ℝ) : ℝ := Real.sqrt ((L * x) ^ 2 + a ^ 2) / Real.sqrt (1 + x ^ 2) ^ 3

-- BEGIN READER ellipse_velocity
theorem ellipse_velocity (L a x : ℝ) :
    HasDerivAt (tip L a)
      (-L * x / Real.sqrt (1 + x ^ 2) ^ 3, a / Real.sqrt (1 + x ^ 2) ^ 3) x := by
  have harg : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 harg
  have he : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt harg.le
  have h : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
      ((2 * x) / (2 * Real.sqrt (1 + x ^ 2))) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).sqrt harg.ne' using 1
    simp
  have hx := (hasDerivAt_const x L).div h hs.ne'
  have hy := ((hasDerivAt_id x).const_mul a).div h hs.ne'
  have h1 : HasDerivAt (fun t : ℝ => L / Real.sqrt (1 + t ^ 2))
      (-L * x/Real.sqrt (1 + x ^ 2) ^ 3) x := by
    convert hx using 1
    field_simp
    ring
  have h2 : HasDerivAt (fun t : ℝ => a * t/Real.sqrt (1 + t ^ 2))
      (a/Real.sqrt (1 + x ^ 2) ^ 3) x := by
    convert hy using 1
    · rfl
    · simp only [id_eq, mul_one]
      field_simp
      nlinarith only [congrArg (fun z : ℝ => a * z) he]
  exact h1.prodMk h2
-- END READER ellipse_velocity

-- BEGIN READER turning_derivative
theorem turning_derivative {L a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (angle L a) (L * a / (a ^ 2 + (L * x) ^ 2)) x := by
  have h := (Real.hasDerivAt_arctan ((L / a)*x)).comp x ((hasDerivAt_id x).const_mul (L / a))
  have hden : 0 < a ^ 2 + (L * x) ^ 2 := by positivity
  convert h using 1
  · rfl
  · field_simp [ha.ne', hden.ne']
-- END READER turning_derivative

-- BEGIN READER tip_turn
theorem tip_turn {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    (∫ x in -(a / L)..a / L, L * a / (a ^ 2 + (L * x) ^ 2)) = Real.pi / 2 := by
  have hcont : Continuous (fun x : ℝ => L * a / (a ^ 2 + (L * x) ^ 2)) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro x
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => turning_derivative ha x) (hcont.intervalIntegrable ..)]
  have hq : L / a * (a / L) = 1 := by field_simp
  simp only [angle, mul_neg, hq, Real.arctan_neg, Real.arctan_one]
  ring
-- END READER tip_turn

-- BEGIN READER tip_speed_bound
theorem tip_speed_bound {L a x : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hx : |x| ≤ a / L) : speed L a x ≤ Real.sqrt 2 * a := by
  have hm : |L * x| ≤ a := by
    rw [abs_mul, abs_of_pos hL]
    simpa [mul_comm] using (le_div_iff₀ hL).mp hx
  have hsq : (L * x) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs (L * x)]
    exact sq_le_sq' (by linarith [abs_nonneg (L * x)]) hm
  have hn : Real.sqrt ((L * x) ^ 2 + a ^ 2) ≤ Real.sqrt 2 * a := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
        mul_pow (Real.sqrt 2) a 2]
  have hd : 1 ≤ Real.sqrt (1 + x ^ 2) := (Real.one_le_sqrt).2 (by nlinarith [sq_nonneg x])
  exact (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hd)).trans hn
-- END READER tip_speed_bound

-- BEGIN READER tip_length_bound
theorem tip_length_bound {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    (∫ x in -(a / L)..a / L, speed L a x) ≤ 2 * Real.sqrt 2 * a ^ 2 / L := by
  have hu : 0 ≤ a / L := (div_pos ha hL).le
  have hab : -(a / L) ≤ a / L := by linarith
  have hcont : Continuous (speed L a) := by
    unfold speed
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    positivity
  calc
    _ ≤ ∫ _x in -(a / L)..a / L, Real.sqrt 2 * a :=
      intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable ..)
        (intervalIntegrable_const) fun x hx => tip_speed_bound hL ha (abs_le.mpr hx)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
-- END READER tip_length_bound

end RicciFlow.Geometry.EllipseTip
