/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChainTrace

/-! # The disk trace under a nonlinear change of complex parameter -/

open Filter
open scoped ContDiff Topology

namespace Complex

/-- At the point in question the derivative is complex linear. Its
complex multiplier is the derivative in the real direction. -/
theorem diskLevi_pullback {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {z : ℂ} (cr : ∀ᶠ w in 𝓝 z, fderiv ℝ φ w I = I * fderiv ℝ φ w 1)
    {F : ℂ → ℝ} (hf : ContDiff ℝ ∞ F) :
    diskLevi (F ∘ φ) z = ‖fderiv ℝ φ z 1‖ ^ 2 * diskLevi F (φ z) := by
  let J : ℂ →L[ℝ] ℂ := I • ContinuousLinearMap.id ℝ ℂ
  have sq (v : ℂ) : J (J v) = -v := by
    change I * (I * v) = -v
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  have h : ∀ᶠ w in 𝓝 z, fderiv ℝ φ w I = J (fderiv ℝ φ w 1) := cr
  have harm := harmonic_of_cauchy_riemann hφ sq h
  have tr {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (x : ℂ) :
      diskLevi g x = (fderiv ℝ (fderiv ℝ g) x 1 1 + fderiv ℝ (fderiv ℝ g) x I I) / 4 := by
    have line (v : ℂ) :
        deriv (deriv (fun t : ℝ => g (x + t * v))) 0 =
          fderiv ℝ (fderiv ℝ g) x v v := Real.line_second_eq_hessian hg _ _
    have hor := line 1
    simp only [mul_one] at hor
    rw [diskLevi, hor, line I]
  have ider : fderiv ℝ φ z I = fderiv ℝ φ z 1 * I := cr.self_of_nhds.trans (mul_comm _ _)
  rw [tr (hf.comp hφ), tr hf, Real.second_composite hφ hf,
    Real.second_composite hφ hf, harm, ider, map_neg]
  have trace := rotated_trace (fderiv ℝ (fderiv ℝ F) (φ z)) (fderiv ℝ φ z 1)
  linarith

/-- A local flat potential contributes precisely the squared norm of
the flat velocity. Its value at the base point need not be zero. -/
theorem diskLevi_flat_lift {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {z : ℂ} (cr : ∀ᶠ w in 𝓝 z, fderiv ℝ φ w I = I * fderiv ℝ φ w 1) (c : ℝ) :
    diskLevi (fun y => 2 * c * (φ y).re ^ 2) z = c * ‖fderiv ℝ φ z 1‖ ^ 2 := by
  let F : ℂ → ℝ := fun y => 2 * c * y.re ^ 2
  have hf : ContDiff ℝ ∞ F := contDiff_const.mul (reCLM.contDiff.pow 2)
  change diskLevi (F ∘ φ) z = _
  rw [diskLevi_pullback hφ cr hf]
  unfold F
  rw [diskLevi_quadratic, mul_comm]

end Complex
