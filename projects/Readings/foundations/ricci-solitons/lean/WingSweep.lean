/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Growing levels of a flying wing

Two integrals on a model cap after the change to the cigar coordinate w.
The last theorems check the sign in a comparison argument. Construction
of the geometric tests, convergence to the model and comparison with
scalar curvature are separate mathematical steps.
-/

open Real intervalIntegral

namespace RicciFlow.Geometry.WingSweep

-- BEGIN READER cap_derivative
theorem cap_derivative {b : ℝ} (hb : 0 < b) (q w : ℝ) :
    HasDerivAt (fun x => (q / b) * x / √(b ^ 2 + (q * x) ^ 2))
      (b * q / (√(b ^ 2 + (q * w) ^ 2)) ^ 3) w := by
  have hp : 0 < b ^ 2 + (q * w) ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  have hd := ((((hasDerivAt_id' w).const_mul q).pow 2).const_add (b ^ 2)).sqrt hp.ne'
  convert ((hasDerivAt_id' w).const_mul (q / b)).div hd hs.ne' using 1
  dsimp only [Pi.pow_apply]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rw [mul_pow] at he
  rw [he]
  ring
-- END READER cap_derivative

-- BEGIN READER cap_integral
theorem cap_integral {b q : ℝ} (hb : 0 < b) (h : b ^ 2 + q ^ 2 = 1) :
    (∫ w in (0 : ℝ)..1, b * q / (√(b ^ 2 + (q * w) ^ 2)) ^ 3) = q / b := by
  have hs (x : ℝ) : 0 < √(b ^ 2 + (q * x) ^ 2) := by positivity
  rw [integral_eq_sub_of_hasDerivAt
    (f := fun x => (q / b) * x / √(b ^ 2 + (q * x) ^ 2))
    (fun x _ => cap_derivative hb q x)
    (Continuous.intervalIntegrable (by
      apply Continuous.div
      · fun_prop
      · fun_prop
      · exact fun x => pow_ne_zero _ (hs x).ne') _ _)]
  simp [h]
-- END READER cap_integral

-- BEGIN READER cap_mass
theorem cap_mass (b v : ℝ) :
    (∫ w in (0 : ℝ)..v, 8 * π * w / b) = 4 * π * v ^ 2 / b := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => 4 * π * x ^ 2 / b)
    (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp
  · convert (((hasDerivAt_id' x).pow 2).const_mul (4 * π)).div_const b using 1
    ring
-- END READER cap_mass

-- BEGIN READER tube_sign
theorem tube_sign {κ rate A D H G R : ℝ} (hk : 0 < κ)
    (hH : H ≤ 3 / A + 32 / D) (hG : G ≤ 1) (hR : R ≤ 64 / D ^ 2)
    (hcost : κ * (3 / A + 32 / D) + 64 / D ^ 2 < κ * (rate - κ)) :
    κ * (H - rate) + κ ^ 2 * G + R < 0 := by
  linarith only [mul_le_mul_of_nonneg_left hH hk.le,
    mul_le_mul_of_nonneg_left hG (sq_nonneg κ), hR, hcost]
-- END READER tube_sign

-- BEGIN READER uniform_cost
theorem uniform_cost {q : ℝ} (hq : 0 < q) :
    q / 16 * (3 / (1024 / q) + 32 / (1024 / q)) + 64 / (1024 / q) ^ 2 <
      q / 16 * (q / 8 - q / 16) := by
  field_simp
  norm_num
-- END READER uniform_cost

end RicciFlow.Geometry.WingSweep
