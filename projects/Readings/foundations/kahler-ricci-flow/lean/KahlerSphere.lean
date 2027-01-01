/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A reference form can vanish before the class leaves the Kähler cone

The height on the unit sphere runs from -1 to 1. We check the two coefficients
and the common mean after the geometric calculation of the Ricci form.
-/

namespace RicciFlow.Geometry.KahlerSphere

open Real

/-- The original representative is positive at every height up to first contact. -/
-- BEGIN READER before_contact
theorem before_contact {h t : ℝ} (hh : -1 ≤ h) (ht : t < 1 / 2) :
    0 < exp h - 2 * t * (1 + h) := by
  rcases hh.eq_or_lt with rfl | hpos
  · simpa using exp_pos (-1)
  have hmul := mul_pos (show 0 < 1 - 2 * t by linarith)
    (show 0 < 1 + h by linarith)
  linarith [add_one_le_exp h]
-- END READER before_contact

/-- At the contact time the unique zero is the equatorial latitude. -/
-- BEGIN READER first_zero
theorem first_zero (h : ℝ) :
    exp h - 2 * (1 / 2) * (1 + h) = 0 ↔ h = 0 := by
  constructor
  · intro he
    by_contra hn
    linarith [add_one_lt_exp hn]
  · rintro rfl
    norm_num
-- END READER first_zero

/-- At the equator the old representative really does change sign. -/
-- BEGIN READER after_contact
theorem after_contact {t : ℝ} (ht : 1 / 2 < t) :
    exp 0 - 2 * t * (1 + 0) < 0 := by
  rw [exp_zero]
  linarith
-- END READER after_contact

/-- Average of the initial density, after integrating out longitude. -/
-- BEGIN READER mean_height_density
theorem mean_height_density :
    (∫ h : ℝ in (-1)..1, exp h) / 2 = (exp 1 - exp (-1)) / 2 := by
  rw [integral_exp]
-- END READER mean_height_density

/-- The average exceeds the amount subtracted even at the last slider setting. -/
-- BEGIN READER room_at_endpoint
theorem room_at_endpoint : 11 / 10 < (exp 1 - exp (-1)) / 2 := by
  rw [exp_neg]
  have h : (exp 1)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [exp_one_gt_d9])
  linarith [exp_one_gt_d9]
-- END READER room_at_endpoint

/-- The corrected segment never touches zero, including at its two ends. -/
-- BEGIN READER segment_positive
theorem segment_positive {h t : ℝ} (ht : 0 ≤ t) (he : t ≤ 11 / 20) :
    0 < (1 - t / (11 / 20)) * exp h +
      (t / (11 / 20)) * ((exp 1 - exp (-1)) / 2 - 11 / 10) := by
  have ha := sub_pos.mpr room_at_endpoint
  have hw : 0 ≤ 1 - t / (11 / 20) := by linarith
  rcases ht.eq_or_lt with rfl | hpos
  · simpa using exp_pos h
  exact add_pos_of_nonneg_of_pos (mul_nonneg hw (exp_pos h).le)
    (mul_pos (by positivity) ha)
-- END READER segment_positive

/-- The two coefficients give precisely the same area at every time.
The omitted common longitude factor is two pi. -/
-- BEGIN READER equal_integrals
theorem equal_integrals (t : ℝ) :
    (∫ h : ℝ in (-1)..1, exp h - 2 * t * (1 + h)) =
    ∫ h : ℝ in (-1)..1, (1 - t / (11 / 20)) * exp h +
      (t / (11 / 20)) * ((exp 1 - exp (-1)) / 2 - 11 / 10) := by
  rw [intervalIntegral.integral_sub (g := fun x : ℝ => 2 * t * (1 + x))
    (continuous_exp.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_add (f := fun x : ℝ => (1 - t / (11 / 20)) * exp x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (g := fun x : ℝ => x) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _)]
  rw [integral_exp, integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring
-- END READER equal_integrals

end RicciFlow.Geometry.KahlerSphere
