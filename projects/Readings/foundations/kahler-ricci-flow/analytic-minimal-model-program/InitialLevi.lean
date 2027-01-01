/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviIntegration
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-! # Starting a family from a smooth real test

The real direction of the parameter contributes the derivative along v
and the imaginary direction contributes minus the derivative along Jv.
-/

open scoped ContDiff

namespace Real

private theorem line_second {F f B : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B) (a : ℝ) :
    deriv (deriv (fun t => F t + t * a * f t + (t * a) ^ 2 * B t / 4)) 0 =
      deriv (deriv F) 0 + 2 * a * deriv f 0 + a ^ 2 * B 0 / 2 := by
  have lin (t : ℝ) : HasDerivAt (fun t => t * a) a t := by
    simpa using (hasDerivAt_id' t).mul_const a
  have d (g : ℝ → ℝ) (h : ContDiff ℝ ∞ g) (t : ℝ) :=
    (h.differentiable (by simp) t).hasDerivAt
  have d₂ (g : ℝ → ℝ) (h : ContDiff ℝ ∞ g) :=
    ((h.deriv' (n := ∞)).differentiable (by simp) 0).hasDerivAt
  have eq : deriv (fun t => F t + t * a * f t + (t * a) ^ 2 * B t / 4) =
      fun t => deriv F t + (a * f t + t * a * deriv f t) +
        (2 * (t * a) * a * B t + (t * a) ^ 2 * deriv B t) / 4 := by
    funext t
    refine Eq.trans (((d F hF t).fun_add ((lin t).fun_mul (d f hf t))).fun_add
      ((((lin t).fun_pow 2).fun_mul (d B hB t)).div_const 4)).deriv ?_
    ring
  rw [eq]
  refine Eq.trans (((d₂ F hF).fun_add (((d f hf 0).const_mul a).fun_add
    ((lin 0).fun_mul (d₂ f hf)))).fun_add
      ((((((lin 0).const_mul 2).mul_const a).fun_mul (d B hB 0)).fun_add
        (((lin 0).fun_pow 2).fun_mul (d₂ B hB))).div_const 4)).deriv ?_
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem spatial_line {F f B : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B) (x v : E) (a : ℝ) :
    deriv (deriv (fun t : ℝ => F (x + t • v) + t * a * f (x + t • v) +
      (t * a) ^ 2 * B (x + t • v) / 4)) 0 =
      deriv (deriv (fun t : ℝ => F (x + t • v))) 0 +
        2 * a * fderiv ℝ f x v + a ^ 2 * B x / 2 := by
  have line : ContDiff ℝ ∞ (fun t : ℝ => x + t • v) := by fun_prop
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [zero_add, one_smul] using! (hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have df : deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  simpa only [Function.comp_def, df, zero_smul, zero_add, add_zero] using
    line_second (hF.comp line) (hf.comp line) (hB.comp line) a

/-- The complex directional Hessian at the central parameter. In the
quadratic term only the value of B at the point enters the formula. -/
theorem leviTest_initial (J : E → E) {F f B : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (hf : ContDiff ℝ ∞ f) (hB : ContDiff ℝ ∞ B) (x v : E) (a c : ℝ) :
    leviTest J (fun p => F p.1 + p.2.1 * f p.1 + p.2.1 ^ 2 * B p.1 / 4) v a c x 0 0 =
      leviTest J (fun p => F p.1) v a c x 0 0 +
        (a * fderiv ℝ f x v - c * fderiv ℝ f x (J v)) / 2 +
        (a ^ 2 + c ^ 2) * B x / 8 := by
  unfold leviTest
  simp only [zero_add]
  rw [spatial_line hF hf hB, spatial_line hF hf hB]
  ring

/-- The exact central margin from the two components of the differential.
Here g is the real squared length of v and N is the real squared dual norm.
The direction need only be nonzero in the product. -/
theorem initial_levi_pos {g N ε p q a c : ℝ} (hg : 0 ≤ g) (hn : 0 ≤ N) (he : 0 < ε)
    (dual : p ^ 2 + q ^ 2 ≤ g * N) (nonzero : 0 < g + (a ^ 2 + c ^ 2)) :
    0 < g / 2 + (a * p - c * q) / 2 + (a ^ 2 + c ^ 2) * (N + ε) / 8 := by
  let z := a ^ 2 + c ^ 2
  have hz : 0 ≤ z := by unfold z; positivity
  by_cases h : z = 0
  · have ha : a = 0 := by unfold z at h; nlinarith [sq_nonneg c]
    have hc : c = 0 := by unfold z at h; nlinarith [sq_nonneg a]
    subst a c
    linarith
  have bound : (a * p - c * q) ^ 2 ≤ z * g * N := by
    have key := mul_le_mul_of_nonneg_left dual hz
    unfold z at *
    linarith [sq_nonneg (a * q + c * p)]
  have main : 0 ≤ 4 * g + 4 * (a * p - c * q) + z * N := by
    have sq : (4 * (a * p - c * q)) ^ 2 ≤ (4 * g + z * N) ^ 2 := by
      nlinarith [sq_nonneg (4 * g - z * N)]
    nlinarith [mul_nonneg hz hn]
  have loss := mul_pos (lt_of_le_of_ne hz (Ne.symm h)) he
  unfold z at main loss
  linarith

end Real
