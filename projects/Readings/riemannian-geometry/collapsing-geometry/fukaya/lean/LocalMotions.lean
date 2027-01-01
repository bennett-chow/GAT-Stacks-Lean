/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Small deck motions and the quotient distance

The local geometry supplies a common set of motions, the commutator estimate
and the two product comparisons. These statements separate the algebraic steps.
-/

namespace RicciFlow.LocalMotions

/-- A pointwise comparison passes to minima even if the minimizing motions change. -/
theorem minimum_comparison {S : Type*} (f g : S → ℝ) (p q : S)
    (hf : ∀ s, f p ≤ f s) (hg : ∀ s, g q ≤ g s)
    {L : ℝ} (h : ∀ s, f s ≤ L * g s ∧ g s ≤ L * f s) :
    f p ≤ L * g q ∧ g q ≤ L * f p := by
  constructor
  · exact (hf q).trans (h q).1
  · exact (hg p).trans (h p).2

/-- Starting with y, all k successive commutations on the left give e. -/
def centralAt {A : Type*} (c : A → A → A) (e : A) : ℕ → A → Prop
  | 0, y => y = e
  | k + 1, y => ∀ x, centralAt c e k (c x y)

/-- Failure at the next level produces a shorter witness at the preceding level. -/
theorem witness_gap {A : Type*} (c : A → A → A) (e : A) (size : A → ℝ)
    (k : ℕ) (y : A) (s θ : ℝ) (hy : ¬centralAt c e (k + 1) y)
    (hs : ∀ z, ¬centralAt c e k z → s ≤ size z)
    (contract : ∀ x, size (c x y) ≤ θ * size y) :
    ∃ x, ¬centralAt c e k (c x y) ∧ s ≤ size (c x y) ∧ size (c x y) ≤ θ * size y := by
  rw [centralAt] at hy
  obtain ⟨x, hx⟩ := not_forall.mp hy
  exact ⟨x, hx, hs _ hx, contract x⟩

/-- Minimality against both signs controls an inner product, allowing a chart error. -/
theorem two_sign_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (ε : ℝ) (hp : ‖x‖ ≤ ‖x + y‖ + ε) (hm : ‖x‖ ≤ ‖x - y‖ + ε) :
    2 * |inner ℝ x y| ≤ ‖y‖ ^ 2 + 2 * ‖x‖ * ε := by
  have lower (u : E) (hu : ‖x‖ ≤ ‖u‖ + ε) : ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ‖x‖ * ε := by
    nlinarith [sq_nonneg (‖x‖ - ‖u‖), mul_le_mul_of_nonneg_left hu (norm_nonneg x)]
  have p := lower _ hp
  have m := lower _ hm
  rw [norm_add_sq_real] at p
  rw [norm_sub_sq_real] at m
  rcases le_total 0 (inner ℝ x y) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

/-- A skew map kills a vector as soon as some positive iterate kills it. -/
theorem skew_iterate_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E → E) (skew : ∀ u v, inner ℝ (L u) v = -inner ℝ u (L v))
    (x : E) (m : ℕ) (h : L^[m + 1] x = 0) : L x = 0 := by
  induction m generalizing x with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply] at h
    have hh := skew x (L x)
    rw [ih (L x) h, inner_zero_right, neg_zero] at hh
    exact inner_self_eq_zero.mp hh

end RicciFlow.LocalMotions
