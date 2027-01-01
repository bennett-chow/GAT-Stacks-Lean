/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An explicit periodic solution of logarithmic diffusion

The classical Poisson profile with exponentially decreasing radius solves
`∂ₜ U = ∂ₓ² log U`. We prove the actual derivative identity, positivity,
smoothness on its nonsingular domain, and period-one normalization when the
wave number is `2 * Real.pi`. Normalization uses Mathlib's existing Poisson
integral formula; `profile_eq_poissonKernel` records the coordinate bridge.

The scalar solution is useful for a two-dimensional conformal Ricci-flow cell.
This module does not construct a Riemannian metric or its conjugate heat kernel,
nor prove a memory-entropy limit or the modulated-flow counterexample.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped ContDiff

namespace PoissonLogDiffusion

/-- The positive denominator of the real angular Poisson profile on `|r| < 1`. -/
noncomputable def denominator (r θ : ℝ) : ℝ := 1 - 2 * r * Real.cos θ + r ^ 2
/-- The real angular form of Mathlib's Poisson kernel; the angle has period `2π`. -/
noncomputable def profile (r θ : ℝ) : ℝ := (1 - r ^ 2) / denominator r θ

lemma denominator_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 0 < denominator r θ := by
  have hc : r * Real.cos θ ≤ |r| := calc
    r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
    _ = |r| * |Real.cos θ| := abs_mul _ _
    _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
    _ = |r| := mul_one _
  have hp : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  dsimp [denominator]
  nlinarith [sq_abs r]

private lemma numerator_pos {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 := by
  nlinarith [sq_abs r, abs_nonneg r]

lemma profile_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 0 < profile r θ :=
  div_pos (numerator_pos hr) (denominator_pos hr θ)

private lemma hasDerivAt_denominator_angle (r θ : ℝ) :
    HasDerivAt (denominator r) (2 * r * Real.sin θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub 1
    |>.add_const (r ^ 2)
  convert h using 1
  · rfl
  · ring

lemma hasDerivAt_profile_radius {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasDerivAt (fun q => profile q θ)
      (2 * ((1 + r ^ 2) * Real.cos θ - 2 * r) / denominator r θ ^ 2) r := by
  have hn := ((hasDerivAt_id r).pow 2).const_sub 1
  have hd := (((hasDerivAt_id r).const_mul 2).mul_const (Real.cos θ)).const_sub 1
    |>.add ((hasDerivAt_id r).pow 2)
  convert hn.div hd (ne_of_gt (denominator_pos hr θ)) using 1
  · rfl
  · dsimp [denominator]
    ring

lemma hasDerivAt_log_profile {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasDerivAt (fun x => Real.log (profile r x))
      (-2 * r * Real.sin θ / denominator r θ) θ := by
  have h := ((hasDerivAt_denominator_angle r θ).log
    (ne_of_gt (denominator_pos hr θ))).const_sub (Real.log (1 - r ^ 2))
  have he : (fun x => Real.log (profile r x)) =
      (fun x => Real.log (1 - r ^ 2) - Real.log (denominator r x)) := by
    funext x
    exact Real.log_div (ne_of_gt (numerator_pos hr)) (ne_of_gt (denominator_pos hr x))
  rw [he]
  convert h using 1
  ring

lemma hasDerivAt_deriv_log_profile {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasDerivAt (deriv (fun x => Real.log (profile r x)))
      (-2 * r * ((1 + r ^ 2) * Real.cos θ - 2 * r) / denominator r θ ^ 2) θ := by
  have he : deriv (fun x => Real.log (profile r x)) =
      fun x => -2 * r * Real.sin x / denominator r x :=
    funext fun x => (hasDerivAt_log_profile hr x).deriv
  rw [he]
  have h := ((Real.hasDerivAt_sin θ).const_mul (-2 * r)).div
    (hasDerivAt_denominator_angle r θ) (ne_of_gt (denominator_pos hr θ))
  convert h using 1
  apply congrArg (fun v : ℝ => v / denominator r θ ^ 2)
  dsimp [denominator]
  have hs := congrArg (fun z : ℝ => 4 * r ^ 2 * z) (Real.sin_sq_add_cos_sq θ)
  nlinarith only [hs]

/-- Radius decay at the square of the spatial wave number. -/
noncomputable def radius (κ r t : ℝ) : ℝ := r * Real.exp (-κ ^ 2 * t)

/-- The explicit scalar solution, with time before the spatial coordinate. -/
noncomputable def solution (κ r t x : ℝ) : ℝ := profile (radius κ r t) (κ * x)

lemma abs_radius_lt_one (κ : ℝ) {r t : ℝ} (hr : |r| < 1) (ht : 0 ≤ t) :
    |radius κ r t| < 1 := by
  have he : Real.exp (-κ ^ 2 * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg κ)) ht)
  calc
    |radius κ r t| = |r| * Real.exp (-κ ^ 2 * t) := by
      simp [radius, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg r)
    _ < 1 := by simpa using hr

lemma solution_pos (κ : ℝ) {r t : ℝ} (hr : |r| < 1) (ht : 0 ≤ t) (x : ℝ) :
    0 < solution κ r t x := profile_pos (abs_radius_lt_one κ hr ht) (κ * x)

lemma hasDerivAt_radius (κ r t : ℝ) :
    HasDerivAt (radius κ r) (-κ ^ 2 * radius κ r t) t := by
  have h := (((hasDerivAt_id t).const_mul (-κ ^ 2)).exp).const_mul r
  convert h using 1
  · rfl
  · dsimp [radius]
    ring

/-- The actual time derivative equals the actual second spatial derivative of `log U`. -/
lemma solution_logarithmic_diffusion (κ : ℝ) {r t : ℝ}
    (hr : |r| < 1) (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun s => solution κ r s x)
      (deriv (deriv (fun y => Real.log (solution κ r t y))) x) t := by
  have hρ := abs_radius_lt_one κ hr ht
  have hx (y : ℝ) : HasDerivAt (fun z : ℝ => κ * z) κ y := by
    simpa using (hasDerivAt_id y).const_mul κ
  have hfirst : deriv (fun y => Real.log (solution κ r t y)) =
      fun y => deriv (fun z => Real.log (profile (radius κ r t) z)) (κ * y) * κ := by
    funext y
    rw [(hasDerivAt_log_profile hρ (κ * y)).deriv]
    exact ((hasDerivAt_log_profile hρ (κ * y)).comp y (hx y)).deriv
  have hsecond := ((hasDerivAt_deriv_log_profile hρ (κ * x)).comp x (hx x)).mul_const κ
  dsimp only [Function.comp_def] at hsecond
  have htime := (hasDerivAt_profile_radius hρ (κ * x)).comp t (hasDerivAt_radius κ r t)
  apply htime.congr_deriv
  rw [hfirst, hsecond.deriv]
  ring

/-- This is the canonical complex Poisson kernel expressed in real angle coordinates. -/
lemma profile_eq_poissonKernel (r θ : ℝ) :
    profile r θ = poissonKernel 0 (r : ℂ) (circleMap 0 1 θ) := by
  have hd : ‖circleMap 0 1 θ - (r : ℂ)‖ ^ 2 = denominator r θ := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [circleMap, Complex.normSq_apply, Complex.exp_ofReal_mul_I, denominator,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [poissonKernel_def]
  simp [sub_zero, norm_circleMap_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, hd,
    profile]

lemma profile_integral_one {r : ℝ} (hr : |r| < 1) :
    ∫ x : ℝ in 0..1, profile r (2 * Real.pi * x) = 1 := by
  have hf : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (1 : ℝ))
      (Metric.closedBall 0 1) := InnerProductSpace.harmonicOnNhd_const 1
  have hw : (r : ℂ) ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hr
  have hc : Real.circleAverage (poissonKernel 0 (r : ℂ)) 0 1 = 1 := by
    have h := hf.circleAverage_poissonKernel_smul hw
    change Real.circleAverage (fun z => poissonKernel 0 (r : ℂ) z * 1) 0 1 = 1 at h
    simpa only [mul_one] using h
  rw [Real.circleAverage_def] at hc
  simp only [← profile_eq_poissonKernel, smul_eq_mul] at hc
  rw [intervalIntegral.integral_comp_mul_left (profile r)
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  simpa only [mul_zero, mul_one, smul_eq_mul] using hc

/-- Probability normalization on one spatial period of the unit-frequency cell. -/
lemma unit_solution_integral_one {r t : ℝ} (hr : |r| < 1) (ht : 0 ≤ t) :
    ∫ x : ℝ in 0..1, solution (2 * Real.pi) r t x = 1 :=
  profile_integral_one (abs_radius_lt_one (2 * Real.pi) hr ht)

lemma unit_solution_periodic (r t : ℝ) : Function.Periodic (solution (2 * Real.pi) r t) 1 := by
  intro x
  dsimp [solution, profile, denominator]
  rw [mul_add, mul_one, Real.cos_add_two_pi]

/-- Joint smoothness in the initial radius, time and spatial coordinate, including a
neighborhood of every allowed time-zero point. -/
lemma solution_contDiffOn (κ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => solution κ p.1 p.2.1 p.2.2)
      {p | |radius κ p.1 p.2.1| < 1} := by
  dsimp only [solution, profile]
  apply ContDiffOn.div
  · dsimp [radius]
    fun_prop
  · dsimp [denominator, radius]
    fun_prop
  · intro p hp
    exact ne_of_gt (denominator_pos hp (κ * p.2.2))

lemma profile_zero_angle {r : ℝ} (hr : |r| < 1) :
    profile r 0 = (1 + r) / (1 - r) := by
  have h1 : 1 - r ≠ 0 := ne_of_gt (by linarith [le_abs_self r])
  dsimp [profile, denominator]
  rw [Real.cos_zero]
  have hd : 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 := by ring
  rw [hd]
  field_simp
  ring

lemma profile_pi {r : ℝ} (hr : |r| < 1) :
    profile r Real.pi = (1 - r) / (1 + r) := by
  have h1 : 1 + r ≠ 0 := ne_of_gt (by linarith [neg_abs_le r])
  dsimp [profile, denominator]
  rw [Real.cos_pi]
  have hd : 1 - 2 * r * -1 + r ^ 2 = (1 + r) ^ 2 := by ring
  rw [hd]
  field_simp
  ring

end PoissonLogDiffusion
