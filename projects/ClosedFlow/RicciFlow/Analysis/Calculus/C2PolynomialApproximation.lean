/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial approximation of an actual twice differentiable function

Approximate the continuous second derivative and choose polynomial primitives
matching the original value and first derivative at the left anchor. The mean
value theorem then controls all three errors on the actual interval. The two
supplied derivatives have genuine HasDerivAt witnesses; no smoothness beyond
a continuous second derivative on the interval is assumed.

This supports scalar-entropy approximation without a general finite-regularity
parabolic pairing theorem. The endpoint derivative witnesses come from an open
C2 neighborhood in that application. Empty and singleton intervals are allowed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
open scoped Polynomial
namespace Polynomial

private theorem exists_real_primitive (q : ℝ[X]) : ∃ p : ℝ[X], p.derivative = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by simp only [derivative_add, hP, hQ]⟩
  | monomial n c =>
    refine ⟨monomial (n+1) (c / (n+1)), ?_⟩
    rw [derivative_monomial_succ]
    congr 1
    exact div_mul_cancel₀ c (by positivity)

/-- Anchored polynomial approximation with explicit errors through the second derivative. -/
theorem exists_c2_approximation_on_Icc {a b ε : ℝ} (hε : 0 < ε)
    (f f₁ f₂ : ℝ → ℝ)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : ContinuousOn f₂ (Icc a b)) :
    ∃ p : ℝ[X], p.eval a = f a ∧ p.derivative.eval a = f₁ a ∧
      ∀ x ∈ Icc a b,
        |p.derivative.derivative.eval x - f₂ x| < ε ∧
        |p.derivative.eval x - f₁ x| ≤ ε * (x-a) ∧
        |p.eval x - f x| ≤ ε * (b-a) * (x-a) := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b f₂ hf₂ ε hε
  obtain ⟨Q, hQ⟩ := exists_real_primitive q
  let q₁ : ℝ[X] := Q + C (f₁ a - Q.eval a)
  have hq₁ : q₁.derivative = q := by simp only [q₁, derivative_add, derivative_C, add_zero, hQ]
  have hq₁a : q₁.eval a = f₁ a := by simp only [q₁, eval_add, eval_C]; ring
  obtain ⟨P, hP⟩ := exists_real_primitive q₁
  let p : ℝ[X] := P + C (f a - P.eval a)
  have hp : p.derivative = q₁ := by simp only [p, derivative_add, derivative_C, add_zero, hP]
  have hpa : p.eval a = f a := by simp only [p, eval_add, eval_C]; ring
  have hb₁ (x : ℝ) (hx : x ∈ Icc a b) :
      |q₁.eval x - f₁ x| ≤ ε * (x-a) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun z => q₁.eval z - f₁ z) (f' := fun z => q.eval z - f₂ z)
      (fun z hz => by simpa only [hq₁, Pi.sub_apply] using
        ((q₁.hasDerivAt z).fun_sub (hf₁ z hz)).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using (hq z ⟨hz.1,hz.2.le⟩).le) x hx
    simpa only [hq₁a, sub_self, sub_zero, Real.norm_eq_abs] using h
  refine ⟨p, hpa, by rw [hp, hq₁a], ?_⟩
  intro x hx
  refine ⟨by simpa only [hp, hq₁] using hq x hx, by simpa only [hp] using hb₁ x hx, ?_⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun z => p.eval z - f z) (f' := fun z => q₁.eval z - f₁ z)
    (fun z hz => by simpa only [hp, Pi.sub_apply] using
      ((p.hasDerivAt z).fun_sub (hf z hz)).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hb₁ z ⟨hz.1,hz.2.le⟩).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2.le a) hε.le)) x hx
  simpa only [hpa, sub_self, sub_zero, Real.norm_eq_abs] using h

end Polynomial
