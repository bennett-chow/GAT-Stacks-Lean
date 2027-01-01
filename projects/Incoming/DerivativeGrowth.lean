/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted estimate of complex derivatives by finite differences.
-/
import ShiftBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iterating the estimate for a translated difference -/

open Filter Metric
open scoped ContDiff Topology

namespace MMPCheck.Projective

/-- Each difference uses a radial margin of size a. Smoothness through
order n at the center suffices. No uniform neighborhood of smoothness
for all orders is required. -/
theorem derivative_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (f : E → ℂ) (x : E) (r C a : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (hra : (n : ℝ) * a < r) (hd : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ C) (hs : ContDiffAt ℂ n f x) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ C * (2 / a) ^ n := by
  induction n generalizing f r C with
  | zero =>
    rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact hb x (mem_ball_self (by simpa using hra))
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hra
    have har : a < r := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le]
    have hx : ContDiffAt ℂ n f x := hs.of_le (by exact_mod_cast Nat.le_succ n)
    rw [← norm_fderiv_iteratedFDeriv]
    apply norm_fderiv_le_of_lip' ℂ (by positivity)
    filter_upwards [hx.eventually (by simp), ball_mem_nhds x ha] with y hy hy'
    let w := y - x
    have hw : ‖w‖ < a := by simpa [w, mem_ball, dist_eq_norm_sub] using hy'
    have hxy : x + w = y := by simp [w]
    obtain ⟨hdg, hbg⟩ := shift_bound f x r C a ha har hd hb w hw
    have hshift : ContDiffAt ℂ n (fun z => f (z + w)) x :=
      (show ContDiffAt ℂ n f (x + w) by rw [hxy]; exact hy).fun_comp x
        (contDiffAt_id.add contDiffAt_const)
    have hg := ih (fun z => f (z + w) - f z) (r - a) (2 * C / a * ‖w‖) (by positivity)
      (by linarith) hdg hbg (hshift.sub hx)
    have ee := iteratedFDeriv_sub_apply hshift hx
    rw [iteratedFDeriv_comp_add_right, hxy] at ee
    rw [← ee]
    exact hg.trans_eq (by rw [pow_succ]; unfold w; ring)

end MMPCheck.Projective
