/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.BumpPrimitive
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Uniform smooth scalar truncations

A single canonical bump gives every truncation scale. The plateau lies
between half the scale and the scale; it is not forced to equal the scale.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace Real

/-- Smooth odd truncations with a second-derivative bound uniform in the
positive scale. They agree with the identity on the inner closed interval,
have derivative in [0,1], and become constant outside the outer interval.
The second derivative vanishes strictly inside the identity interval. -/
theorem exists_smooth_truncation :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 0 < Z → ∃ η : ℝ → ℝ,
      ContDiff ℝ ∞ η ∧
      (∀ x, η (-x) = -η x) ∧
      (∀ x, |η x| ≤ Z) ∧
      (∀ x, |x| ≤ Z / 2 → η x = x) ∧
      (∀ x, deriv η x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, |x| ≤ Z / 2 → deriv η x = 1) ∧
      (∀ x, Z ≤ |x| → deriv η x = 0) ∧
      (∀ x, |deriv (deriv η) x| ≤ C / Z) ∧
      (∀ x, |x| < Z / 2 → deriv (deriv η) x = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous
    ((b.contDiff : ContDiff ℝ ∞ b).continuous_deriv (by simp))
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro Z hZ
  let η := fun x : ℝ => Z * b.integralFromZero (x / Z)
  have hder (x : ℝ) : HasDerivAt η (b (x / Z)) x := by
    have hd : HasDerivAt η (Z * (b (x / Z) * (1 / Z))) x := by
      simpa only [Function.comp_def, id_eq] using
        ((b.hasDerivAt_integralFromZero (x / Z)).comp x
          ((hasDerivAt_id x).div_const Z)).const_mul Z
    apply hd.congr_deriv
    field_simp [hZ.ne']
  have hd : deriv η = fun x => b (x / Z) := funext (fun x => (hder x).deriv)
  have hsecond (x : ℝ) : deriv (deriv η) x = deriv b (x / Z) / Z := by
    rw [hd]
    simpa only [Function.comp_def, id_eq, div_eq_mul_inv, one_mul] using
      ((((b.contDiff : ContDiff ℝ ∞ b).differentiable (by simp)) (x / Z)).hasDerivAt.comp x
        ((hasDerivAt_id x).div_const Z)).deriv
  have hinner {x : ℝ} (hx : |x| ≤ Z / 2) : |x / Z| ≤ b.rIn := by
    change |x / Z| ≤ 1 / 2
    rw [abs_div, abs_of_pos hZ]
    exact (div_le_iff₀ hZ).mpr (by linarith only [hx])
  refine ⟨η, contDiff_const.mul
    (b.contDiff_integralFromZero.comp (contDiff_id.div_const Z)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [η]
    rw [neg_div, b.integralFromZero_neg, mul_neg]
  · intro x
    change |Z * b.integralFromZero (x / Z)| ≤ Z
    rw [abs_mul, abs_of_pos hZ]
    simpa only [b, mul_one] using
      mul_le_mul_of_nonneg_left (b.abs_integralFromZero_le (x / Z)) hZ.le
  · intro x hx
    change Z * b.integralFromZero (x / Z) = x
    rw [b.integralFromZero_eq_self (hinner hx), mul_div_cancel₀ _ hZ.ne']
  · intro x
    rw [hd]
    exact ⟨b.nonneg, b.le_one⟩
  · intro x hx
    rw [hd]
    apply b.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hinner hx
  · intro x hx
    rw [hd]
    apply b.zero_of_le_dist
    change 1 ≤ dist (x / Z) (0 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hZ]
    exact (le_div_iff₀ hZ).mpr (by simpa only [one_mul] using hx)
  · intro x
    rw [hsecond, abs_div, abs_of_pos hZ]
    apply div_le_div_of_nonneg_right _ hZ.le
    have hb' : |deriv b (x / Z)| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB (x / Z)
    exact hb'.trans (le_max_left _ _)
  · intro x hx
    rw [hsecond]
    have hx' : x / Z ∈ Metric.ball (0 : ℝ) b.rIn := by
      change dist (x / Z) (0 : ℝ) < 1 / 2
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hZ]
      exact (div_lt_iff₀ hZ).mpr (by linarith only [hx])
    have hz := (b.eventuallyEq_one_of_mem_ball hx').deriv_eq
    change deriv b (x / Z) = deriv (fun _ : ℝ => (1 : ℝ)) (x / Z) at hz
    rw [deriv_const] at hz
    rw [hz, zero_div]

end Real
