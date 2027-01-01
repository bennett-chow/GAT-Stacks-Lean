/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskHessian

/-! # The converse circle test for smooth functions

If the trace is negative, dilate to a small disk where it is bounded
above by a negative constant. Negate the function and subtract a small
positive quadratic. Its strict submean estimate contradicts the test.
-/

open MeasureTheory Filter Metric
open scoped ContDiff Topology

namespace Complex

variable {f : ℂ → ℝ}

/-- The expression defining the quarter Laplacian is continuous for
a smooth function. -/
theorem continuous_diskLevi (hf : ContDiff ℝ ∞ f) : Continuous (diskLevi f) := by
  have line (v : ℂ) : Continuous (fun z =>
      deriv (deriv (fun t : ℝ => f (z + t * v))) 0) := by
    have h := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have c : Continuous (fun z => fderiv ℝ (fderiv ℝ f) z v v) :=
      (h.continuous.clm_apply continuous_const).clm_apply continuous_const
    simpa only [← Real.line_second_eq_hessian hf, real_smul] using c
  have hor := line 1
  simp only [mul_one] at hor
  exact (hor.add (line I)).div_const _

/-- Negating a smooth function changes the sign of its quarter Laplacian. -/
theorem diskLevi_neg (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    diskLevi (fun y => -f y) z = -diskLevi f z := by
  have hz := diskLevi_add hf hf.neg z
  have zero : (fun y => f y + -f y) = (fun _ => (0 : ℝ)) := by ext; simp
  rw [zero, show diskLevi (fun _ => 0) z = 0 by simp [diskLevi]] at hz
  linarith

/-- A radial quadratic costs the same constant on the entire disk.
Rotate the one-axis computation by i to obtain the other half. -/
theorem diskLevi_norm_sq (C : ℝ) (z : ℂ) :
    diskLevi (fun y => C * ‖y‖ ^ 2) z = C := by
  let g := fun y : ℂ => 2 * (C / 2) * y.re ^ 2
  have cg : ContDiff ℝ ∞ g := contDiff_const.mul (reCLM.contDiff.pow 2)
  have rot : ContDiff ℝ ∞ (fun y => g (I * y)) := cg.comp (contDiff_const.mul contDiff_id)
  have eq : (fun y : ℂ => C * ‖y‖ ^ 2) = fun y => g y + g (I * y) := by
    funext y
    unfold g
    rw [← normSq_eq_norm_sq, normSq_apply, I_mul_re]
    ring
  rw [eq, diskLevi_add cg rot z, diskLevi_scale cg, norm_I]
  unfold g
  rw [diskLevi_quadratic, diskLevi_quadratic]
  ring

/-- A strictly positive quarter Laplacian suffices for the disk
inequality without approximations or differentiating the average. -/
theorem submean_of_diskLevi_pos (hf : ContDiff ℝ ∞ f)
    (pos : ∀ z : ℂ, ‖z‖ < 1 → 0 < diskLevi f z)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    f 0 ≤ ∫ i : Circle, f i ∂ν := by
  have approx : HasStrictDiskApproximation f := by
    intro i ε he
    refine ⟨fun y => f ((i : ℂ) * y), hf.comp (contDiff_const.mul contDiff_id), ?_,
      fun z _ => by simpa using he.le⟩
    intro z hz
    rw [diskLevi_scale hf, Circle.norm_coe, one_pow, one_mul]
    exact pos _ (by simpa using hz)
  exact approx.submean (hf.continuous.comp continuous_subtype_val) ν

end Complex
