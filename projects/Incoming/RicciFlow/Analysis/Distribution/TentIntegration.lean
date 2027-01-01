/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.TentSpatial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Integrating a smooth differential inequality against a tent

The two halves are paired on the positive half interval. This keeps
the sign of the reflected derivative explicit, including the center term.
-/

open Set MeasureTheory

namespace Real

variable {f g : ℝ → ℝ} {d : ℝ}

theorem tentValue_add (hf : Continuous f) (hg : Continuous g) (d : ℝ) :
    tentValue (fun x => f x + g x) d = tentValue f d + tentValue g d := by
  have split (x : ℝ) : (d - x) * (f x + g x + (f (-x) + g (-x))) =
      (d - x) * (f x + f (-x)) + (d - x) * (g x + g (-x)) := by ring
  unfold tentValue
  simp only [split]
  rw [intervalIntegral.integral_add, add_div]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem tentValue_const_mul (a : ℝ) (f : ℝ → ℝ) (d : ℝ) :
    tentValue (fun x => a * f x) d = a * tentValue f d := by
  have move (x : ℝ) : (d - x) * (a * f x + a * f (-x)) =
      a * ((d - x) * (f x + f (-x))) := by ring
  unfold tentValue
  simp only [move]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

/-- One integration by parts. At zero the odd difference vanishes. -/
theorem tentValue_deriv (hf : Differentiable ℝ f) (hc : Continuous (deriv f)) (d : ℝ) :
    tentValue (deriv f) d = tentSlope f d := by
  let p (x : ℝ) := f x - f (-x)
  let q (x : ℝ) := deriv f x + deriv f (-x)
  have hp (x : ℝ) : HasDerivAt p (q x) x := by
    have h := (hf x).hasDerivAt.sub
      ((hf (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)
    simpa only [p, q, Function.comp_def, mul_neg, mul_one, sub_neg_eq_add] using! h
  have hq : Continuous q := hc.add (hc.comp continuous_neg)
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := d) (u := fun x : ℝ => d - x) (u' := fun _ => (-1 : ℝ))
    (v := p) (v' := q) (continuous_const.sub continuous_id').continuousOn
    (continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt).continuousOn
    (fun x _ => (hasDerivAt_id' x).const_sub d) (fun x _ => hp x)
    (continuous_const.intervalIntegrable _ _) (hq.intervalIntegrable _ _)
  simp only [sub_self, zero_mul, neg_zero, p, mul_zero, neg_one_mul,
    intervalIntegral.integral_neg, sub_zero, zero_sub, neg_neg] at e
  exact congrArg (fun a : ℝ => a / d ^ 2) e

/-- The second derivative contributes exactly two endpoints and the center. -/
theorem tentSlope_deriv (hf : Differentiable ℝ f) (hc : Continuous (deriv f)) (d : ℝ) :
    tentSlope (deriv f) d = 4 * tentDiagonal f d := by
  have h (x : ℝ) : HasDerivAt (fun t => f t + f (-t)) (deriv f x - deriv f (-x)) x := by
    simpa only [Function.comp_def, mul_neg, mul_one, sub_eq_add_neg] using!
      (hf x).hasDerivAt.add ((hf (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)
  unfold tentSlope tentDiagonal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((hc.sub (hc.comp continuous_neg)).intervalIntegrable _ _), neg_zero]
  ring

/-- Smooth positivity on the closed interval suffices. This is the only
place in the passage to the three entries where derivatives are integrated. -/
theorem tent_nonneg_of_smooth {A M H : ℝ → ℝ} {s : ℝ} (hd : 0 < d)
    (hA : Continuous A) (hM : Differentiable ℝ M) (hM' : Continuous (deriv M))
    (hH : Differentiable ℝ H) (hH' : Differentiable ℝ (deriv H))
    (hH'' : Continuous (deriv (deriv H)))
    (pos : ∀ x ∈ Icc (-d) d, 0 ≤ A x + s * deriv M x + s ^ 2 * deriv (deriv H) x) :
    0 ≤ tentValue A d + s * tentSlope M d + 4 * s ^ 2 * tentDiagonal H d := by
  let P (x : ℝ) := A x + s * deriv M x + s ^ 2 * deriv (deriv H) x
  have test : 0 ≤ tentValue P d := by
    apply div_nonneg _ (sq_nonneg _)
    apply intervalIntegral.integral_nonneg hd.le
    rintro x ⟨a, b⟩
    exact mul_nonneg (sub_nonneg.mpr b) (add_nonneg
      (pos x ⟨by linarith, b⟩) (pos (-x) ⟨by linarith, by linarith⟩))
  unfold P at test
  rw [tentValue_add (f := fun x => A x + s * deriv M x) (g := fun x => s ^ 2 * deriv (deriv H) x)
      (by fun_prop) (by fun_prop),
    tentValue_add (g := fun x => s * deriv M x) hA (by fun_prop),
    tentValue_const_mul, tentValue_const_mul,
    tentValue_deriv hM hM', tentValue_deriv hH' hH'',
    tentSlope_deriv hH hH'.continuous] at test
  linarith

end Real
