/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Tactic

/-! # A compactly supported turning of horizontal trajectories in a square -/

noncomputable section
open Set Filter Complex
open scoped ContDiff Manifold Topology

namespace RicciFlow.Topology.SquareTwist

/-- The diagram is translated by (1/2,1/2). The two radii are 1/8 and 3/8. -/
def weight (r : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 * (r - 1 / 64))

def twist (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((a * weight (Complex.normSq z) : ℝ) : ℂ) * Complex.I) * z

-- BEGIN READER inner_weight
theorem inner_weight {r : ℝ} (hr : r ≤ 1 / 64) : weight r = 1 := by
  rw [weight, Real.smoothTransition.zero_iff_nonpos.mpr (by linarith), sub_zero]
-- END READER inner_weight

-- BEGIN READER outer_weight
theorem outer_weight {r : ℝ} (hr : 9 / 64 ≤ r) : weight r = 0 := by
  rw [weight, Real.smoothTransition.eq_one_iff_one_le.mpr (by linarith), sub_self]
-- END READER outer_weight

-- BEGIN READER preserves_radius
theorem preserves_radius (a : ℝ) (z : ℂ) : ‖twist a z‖ = ‖z‖ := by
  rw [twist, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
-- END READER preserves_radius

-- BEGIN READER twists_add
theorem twists_add (a b : ℝ) (z : ℂ) : twist a (twist b z) = twist (a + b) z := by
  have h : Complex.normSq (twist b z) = Complex.normSq z := by
    simp only [Complex.normSq_eq_norm_sq, preserves_radius]
  unfold twist
  change Complex.exp (↑(a * weight (Complex.normSq (twist b z))) * I) *
    (Complex.exp (↑(b * weight (Complex.normSq z)) * I) * z) = _
  rw [h, ← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring
-- END READER twists_add

-- BEGIN READER smooth_twist
theorem smooth_twist : ContDiff ℝ ∞ (fun q : ℝ × ℂ => twist q.1 q.2) := by
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℂ => Complex.normSq q.2) := by
    change ContDiff ℝ ∞ (fun q : ℝ × ℂ => q.2.re * q.2.re + q.2.im * q.2.im)
    exact ((Complex.reCLM.contDiff.comp contDiff_snd).mul
      (Complex.reCLM.contDiff.comp contDiff_snd)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_snd))
  have hw : ContDiff ℝ ∞ (fun q : ℝ × ℂ => weight (Complex.normSq q.2)) := by
    unfold weight
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (hs.sub contDiff_const)))
  unfold twist
  exact (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul hw)).mul contDiff_const)).mul contDiff_snd
-- END READER smooth_twist

@[simp] private theorem twist_zero (z : ℂ) : twist 0 z = z := by simp [twist]

/-- Each slice is an honest smooth diffeomorphism of the plane. -/
def twistDiffeo (a : ℝ) : ℂ ≃ₘ[ℝ] ℂ where
  toFun := twist a
  invFun := twist (-a)
  left_inv z := by rw [twists_add, neg_add_cancel, twist_zero]
  right_inv z := by rw [twists_add, add_neg_cancel, twist_zero]
  contMDiff_toFun := (smooth_twist.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := (smooth_twist.comp (contDiff_const.prodMk contDiff_id)).contMDiff

-- BEGIN READER inverse_twist
theorem inverse_twist (a : ℝ) (z : ℂ) : (twistDiffeo a).symm z = twist (-a) z := by
  rfl
-- END READER inverse_twist

-- BEGIN READER fixed_collar
theorem fixed_collar {z : ℂ} (hz : (3 : ℝ) / 8 ≤ ‖z‖) (a : ℝ) : twist a z = z := by
  have h : (9 : ℝ) / 64 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖z‖ - 3 / 8)]
  simp [twist, outer_weight h]
-- END READER fixed_collar

-- BEGIN READER half_turn_near_center
theorem half_turn_near_center {z : ℂ} (hz : ‖z‖ ≤ (1 : ℝ) / 8) :
    twist Real.pi z = -z := by
  have h : Complex.normSq z ≤ 1 / 64 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1 / 8 + ‖z‖ by positivity)]
  simp [twist, inner_weight h, Complex.exp_pi_mul_I]
-- END READER half_turn_near_center

-- BEGIN READER reversed_derivative
theorem reversed_derivative :
    HasFDerivAt (twist Real.pi) (-ContinuousLinearMap.id ℝ ℂ) 0 := by
  apply (hasFDerivAt_id (0 : ℂ)).neg.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < (1 : ℝ) / 8 by norm_num)] with z hz
  exact half_turn_near_center (le_of_lt (by simpa using hz))
-- END READER reversed_derivative

-- BEGIN READER transported_trajectory
theorem transported_trajectory (a y t : ℝ) :
    HasDerivAt (fun s : ℝ => twist a ((s : ℂ) + y * I))
      (fderiv ℝ (twist a) ((t : ℂ) + y * I) 1) t := by
  have hf : DifferentiableAt ℝ (twist a) ((t : ℂ) + y * I) :=
    ((smooth_twist.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  have hh : HasDerivAt (fun s : ℝ => (s : ℂ) + y * I) 1 t := by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I)
  exact hf.hasFDerivAt.comp_hasDerivAt t hh
-- END READER transported_trajectory

-- BEGIN READER zero_midpoint_field
theorem zero_midpoint_field :
    (1 / 2 : ℝ) • (fderiv ℝ (twist Real.pi) 0 (1 : ℂ)) + (1 / 2 : ℝ) • (1 : ℂ) = 0 := by
  rw [reversed_derivative.fderiv]
  simp
-- END READER zero_midpoint_field

end RicciFlow.Topology.SquareTwist

