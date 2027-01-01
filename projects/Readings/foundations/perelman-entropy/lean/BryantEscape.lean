/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Predicting a score from the endpoint

The analytic input identifying the heat scores, their conditional expectations
and the stochastic integral is in the written proof.
-/

namespace RicciFlow.Analysis.Entropy

open Set MeasureTheory
open scoped InnerProductSpace Interval

/-- An integrated identity for a weight vanishing at the two ends. -/
-- BEGIN READER centered_weight_pairing
theorem centered_weight_pairing (F D H h : ℝ → ℝ)
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt F (-D x) x)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt H (h x) x)
    (h₀ : H 0 = 0) (h₁ : H 1 = 0)
    (hi : IntervalIntegrable (fun x => h x * F x) volume 0 1)
    (hj : IntervalIntegrable (fun x => H x * D x) volume 0 1) :
    (∫ x in (0 : ℝ)..1, h x * F x) = ∫ x in (0 : ℝ)..1, H x * D x := by
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub hi hj]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => H y * F y) (h x * F x - H x * D x) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have ht := (hH x hx).mul (hF x hx)
    rw [mul_neg, ← sub_eq_add_neg] at ht
    exact ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)]
  simp [h₀, h₁]
-- END READER centered_weight_pairing

/-- The centered parabolic weight has mean zero. -/
-- BEGIN READER centered_bridge_integral
theorem centered_bridge_integral :
    (∫ u in (0 : ℝ)..1, (u * (1 - u) - 1 / 6)) = 0 := by
  let F := fun u : ℝ => u ^ 2 / 2 - u ^ 3 / 3 - u / 6
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (u * (1 - u) - 1 / 6) u := by
    intro u _
    unfold F
    convert ((((hasDerivAt_id' u).pow 2).div_const 2).sub
      (((hasDerivAt_id' u).pow 3).div_const 3)).sub ((hasDerivAt_id' u).div_const 6) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [F]
-- END READER centered_bridge_integral

/-- The optimal constant and the residual energy of the parabolic weight. -/
-- BEGIN READER bridge_prediction_cost
theorem bridge_prediction_cost (a : ℝ) :
    (∫ u in (0 : ℝ)..1, (u * (1 - u) - a) ^ 2) = (a - 1 / 6) ^ 2 + 1 / 180 := by
  let F := fun u : ℝ =>
    u ^ 5 / 5 - u ^ 4 / 2 + (u ^ 3 / 3) * (1 + 2 * a) - u ^ 2 * a + u * a ^ 2
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((u * (1 - u) - a) ^ 2) u := by
    intro u _
    unfold F
    have hu := hasDerivAt_id' u
    have h₁ := ((hu.pow 5).div_const 5).sub ((hu.pow 4).div_const 2)
    have h₂ := h₁.add (((hu.pow 3).div_const 3).mul_const (1 + 2 * a))
    convert (h₂.sub ((hu.pow 2).mul_const a)).add (hu.mul_const (a ^ 2)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold F
  ring
-- END READER bridge_prediction_cost

/-- Control both the visible and the invisible parts of an approximation error. -/
-- BEGIN READER endpoint_residual_identity
theorem endpoint_residual_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r p z : E) (hr : ⟪r - p, p⟫_ℝ = 0) (hz : ⟪z, p⟫_ℝ = 0) :
    ‖r - p - z‖ ^ 2 + ‖p‖ ^ 2 = ‖r - z‖ ^ 2 := by
  have ho : ⟪r - p - z, p⟫_ℝ = 0 := by rw [inner_sub_left, hr, hz, sub_zero]
  have he := norm_add_sq_real (r - p - z) p
  rw [ho, mul_zero, add_zero, sub_right_comm, sub_add_cancel] at he
  rw [sub_right_comm]
  exact he.symm
-- END READER endpoint_residual_identity

/-- A relative dissipation bound implies a strictly negative product derivative. -/
-- BEGIN READER transverse_profile_derivative
theorem transverse_profile_derivative {z J : ℝ → ℝ} {c k j : ℝ}
    (hz : 0 < z c) (dz : HasDerivAt z (k * (1 + z c)) c)
    (dJ : HasDerivAt J j c) (hd : j < -(k * (1 + z c) / z c) * J c) :
    deriv (fun u => z u * J u) c < 0 := by
  change deriv (z * J) c < 0
  rw [(dz.mul dJ).deriv]
  have h := mul_lt_mul_of_pos_left hd hz
  have he : z c * (-(k * (1 + z c) / z c) * J c) = -(k * (1 + z c) * J c) := by
    field_simp
  linarith
-- END READER transverse_profile_derivative

end RicciFlow.Analysis.Entropy
