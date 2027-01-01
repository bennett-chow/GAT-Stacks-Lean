/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving the pole of a heat kernel

Analytic steps in the Bryant example. The stochastic estimates, identification
of the Hilbert-space vectors and geometric hypotheses are supplied in the text.
-/

namespace RicciFlow.Analysis.Entropy

open Set Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Endpoint contraction from a convex history of squared projection norms. -/
-- BEGIN READER endpoint_projection_bound
theorem endpoint_projection_bound {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {v : ℝ → ℝ} (hc : ConvexOn ℝ (Icc 0 t) v) (h0 : v 0 = 0)
    (Y P G : E) (hp : ⟪P, P⟫_ℝ = ⟪Y, G⟫_ℝ)
    (hsq : v s = ‖G‖ ^ 2) (htq : v t = ‖P‖ ^ 2) :
    t * ‖P‖ ^ 2 ≤ s * ‖Y‖ ^ 2 := by
  have ht := hs.trans hst
  have hv := hc.secant_mono_aux1 (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) hs hst
  rw [h0, hsq, htq, mul_zero, zero_add, sub_zero, sub_zero] at hv
  have cs := real_inner_mul_inner_self_le Y G
  rw [← hp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at cs
  by_cases hz : P = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < ‖P‖ ^ 2 by positivity)
  calc
    _ = t * (‖P‖ ^ 2 * ‖P‖ ^ 2) := by ring
    _ ≤ t * (‖Y‖ ^ 2 * ‖G‖ ^ 2) := by gcongr
    _ = ‖Y‖ ^ 2 * (t * ‖G‖ ^ 2) := by ring
    _ ≤ ‖Y‖ ^ 2 * (s * ‖P‖ ^ 2) := by gcongr
    _ = _ := by ring
-- END READER endpoint_projection_bound

/-- A unit test attaining the limiting upper bound determines the norm. -/
-- BEGIN READER norm_limit_of_sharp_test
theorem norm_limit_of_sharp_test {P W : ℝ → E} {u : ℝ → ℝ} {c : ℝ}
    (hw : ∀ᶠ t in atTop, ‖W t‖ ≤ 1)
    (htest : Tendsto (fun t => ⟪P t, W t⟫_ℝ) atTop (𝓝 c))
    (hupper : ∀ᶠ t in atTop, ‖P t‖ ≤ u t)
    (hu : Tendsto u atTop (𝓝 c)) :
    Tendsto (fun t => ‖P t‖ ^ 2) atTop (𝓝 (c ^ 2)) := by
  have h : Tendsto (fun t => ‖P t‖) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htest hu ?_ hupper
    filter_upwards [hw] with t hW
    calc
      ⟪P t, W t⟫_ℝ ≤ |⟪P t, W t⟫_ℝ| := le_abs_self _
      _ ≤ ‖P t‖ * ‖W t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖P t‖ * 1 := mul_le_mul_of_nonneg_left hW (norm_nonneg _)
      _ = _ := mul_one _
  exact h.pow 2
-- END READER norm_limit_of_sharp_test

/-- The contribution to a derivative from one power in the primitive. -/
-- BEGIN READER angular_power_derivative
theorem angular_power_derivative (A p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s * (-A * s ^ (-p)))
      ((p - 1) * A * t ^ (-p)) t := by
  have h := (hasDerivAt_id' t).mul
    ((Real.hasDerivAt_rpow_const (p := -p) (x := t) (Or.inl ht.ne')).const_mul (-A))
  rw [Real.rpow_sub_one ht.ne'] at h
  convert h using 1
  field_simp
  ring
-- END READER angular_power_derivative

/-- A radial mode growing faster than the oscillation bound has zero coefficient. -/
-- BEGIN READER faster_mode_vanishes
theorem faster_mode_vanishes {a b c C : ℝ} {h : ℝ → ℝ} (hab : a < b)
    (hh : Tendsto (fun r => h r / r ^ b) atTop (𝓝 1))
    (hbound : ∀ᶠ r in atTop, |c * h r| ≤ C * r ^ a) :
    c = 0 := by
  have hl := (hh.const_mul c).abs
  have hr := (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).const_mul C
  have hle : |c * 1| ≤ C * 0 := by
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with r hc hr
    change |c * (h r / r ^ b)| ≤ C * r ^ (-(b - a))
    rw [← mul_div_assoc, abs_div, abs_of_pos (Real.rpow_pos_of_pos hr b),
      neg_sub, Real.rpow_sub hr, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (Real.rpow_nonneg hr.le b)
  simpa using hle
-- END READER faster_mode_vanishes

/-- The squared norm of the score dominates the normalized covariance. -/
-- BEGIN READER score_lower_bound
theorem score_lower_bound (S M : E) {t d : ℝ}
    (hcov : ⟪S, M⟫_ℝ = d) (hvar : ‖M‖ ^ 2 ≤ 2 * t) :
    d ^ 2 ≤ 2 * t * ‖S‖ ^ 2 := by
  have cs := real_inner_mul_inner_self_le S M
  rw [hcov, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at cs
  rw [sq d, mul_comm (2 * t)]
  exact cs.trans (mul_le_mul_of_nonneg_left hvar (sq_nonneg _))
-- END READER score_lower_bound

end RicciFlow.Analysis.Entropy
