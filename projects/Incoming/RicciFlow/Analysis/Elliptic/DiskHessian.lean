/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskPenalty
import Mathlib.Tactic.Module

/-! # The quarter Laplacian under a complex change of scale -/

open scoped ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

private theorem line_first (h : Differentiable ℝ f) (x v : E) :
    deriv (fun t : ℝ => f (x + t • v)) = fun t => fderiv ℝ f (x + t • v) v := by
  funext t
  have line : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa only [zero_add, one_smul, one_mul] using!
      (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const v)
  exact ((h _).hasFDerivAt.comp_hasDerivAt t line).deriv

/-- The second derivative on the real line through x with velocity v
is the quadratic evaluation of the real second derivative. -/
theorem line_second_eq_hessian (h : ContDiff ℝ ∞ f) (x v : E) :
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  let g := fun y => fderiv ℝ f y v
  have first := h.fderiv_right (m := ∞) (by simp)
  have hg : Differentiable ℝ g := (first.clm_apply contDiff_const).differentiable (by simp)
  rw [line_first (h.differentiable (by simp))]
  change deriv (fun t : ℝ => g (x + t • v)) 0 = _
  simp only [line_first hg, zero_smul, add_zero]
  unfold g
  rw [fderiv_clm_apply (first.differentiable (by simp) _) (differentiableAt_const v)]
  simp

end Real

namespace Complex

/-- For any real bilinear form the two rotated diagonal evaluations
add to the old trace times the squared scale. The off-diagonal terms
cancel without a symmetry hypothesis. -/
theorem rotated_trace (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (w : ℂ) :
    H w w + H (w * I) (w * I) = ‖w‖ ^ 2 * (H 1 1 + H I I) := by
  have reim : w.re • (1 : ℂ) + w.im • I = w := by
    simp [real_smul, re_add_im]
  have rot : (-w.im) • (1 : ℂ) + w.re • I = w * I := by
    simp only [real_smul, mul_one]
    simpa only [mul_I_re, mul_I_im] using re_add_im (w * I)
  have eq (a b : ℝ) : H (a • (1 : ℂ) + b • I) (a • (1 : ℂ) + b • I) =
      a * (a * H 1 1 + b * H 1 I) + b * (a * H I 1 + b * H I I) := by
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    ring
  have hv := eq w.re w.im
  have hr := eq (-w.im) w.re
  rw [reim] at hv
  rw [rot] at hr
  rw [hv, hr, ← normSq_eq_norm_sq, normSq_apply]
  ring

variable {f : ℂ → ℝ}

/-- Scaling and rotating the argument multiplies the quarter Laplacian
by the squared norm of the multiplier. -/
theorem diskLevi_scale (hf : ContDiff ℝ ∞ f) (w z : ℂ) :
    diskLevi (fun y => f (w * y)) z = ‖w‖ ^ 2 * diskLevi f (w * z) := by
  have line (v : ℂ) :
      deriv (deriv (fun t : ℝ => f (w * (z + t * v)))) 0 =
        fderiv ℝ (fderiv ℝ f) (w * z) (w * v) (w * v) := by
    rw [← Real.line_second_eq_hessian hf]
    have eq : (fun t : ℝ => f (w * (z + t * v))) = fun t : ℝ => f (w * z + t • (w * v)) := by
      funext t
      rw [real_smul, mul_add, mul_left_comm w (t : ℂ)]
    rw [eq]
  have hor := line 1
  simp only [mul_one] at hor
  have basis (v : ℂ) :
      deriv (deriv (fun t : ℝ => f (w * z + t * v))) 0 =
        fderiv ℝ (fderiv ℝ f) (w * z) v v := Real.line_second_eq_hessian hf _ _
  have one := basis 1
  simp only [mul_one] at one
  unfold diskLevi
  rw [hor, line I, one, basis I, rotated_trace]
  ring

end Complex
