/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianProfile
import RicciFlow.Analysis.Integration.TranslatedProfile

/-!
# Uniform shifted-profile width bounds

Explicit amplitude and support bounds control the actual shifted Gaussian
multiplier uniformly in its longitudinal shift. Continuous compact profiles
supply those bounds and hence constants K at least one and Q nonnegative,
independent of width and shift, with multiplier at most K exp(Q R^2) for R>=1.
-/

noncomputable section
open GaussianCalculus
namespace AnalyticMMP.TerminalMetric
/-- Explicit support and amplitude bounds control the shifted multiplier uniformly in its shift. -/
theorem gaussianPlaneProfile_shift_rescaled_bounds
    {a b : ℝ → ℝ} {A B u v R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha : ∀ x, a x ≤ A) (hb : ∀ x, b x ≤ B)
    (hsA : ∀ x, a x ≠ 0 → |x| ≤ u)
    (hsB : ∀ x, b x ≠ 0 → |x| ≤ v)
    (hR : 1 ≤ R) (s x y : ℝ) :
    0 ≤ gaussianPlaneProfile a (rescaledDensity b R) 0 (x - s, y) ∧
    gaussianPlaneProfile a (rescaledDensity b R) 0 (x - s, y) ≤
      (4 * Real.pi * A * B * Real.exp (u ^ 2 / 4)) *
        Real.exp (v ^ 2 * R ^ 2 / 4) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨gaussianPlaneProfile_nonneg ha0 (rescaledDensity_nonneg hb0 hRp.le) _ _, ?_⟩
  by_cases hax : a (x - s) = 0
  · simp only [gaussianPlaneProfile, sub_zero, hax, mul_zero, zero_mul]
    positivity
  by_cases hby : b (y / R) = 0
  · simp only [gaussianPlaneProfile, rescaledDensity, hby, zero_div, mul_zero, zero_mul]
    positivity
  have hxu := hsA (x - s) hax
  have hyv := hsB (y / R) hby
  have hxsq : (x - s) ^ 2 ≤ u ^ 2 := by
    nlinarith [sq_abs (x - s), abs_nonneg (x - s)]
  have hyR : |y| ≤ v * R := by
    rwa [abs_div, abs_of_pos hRp, div_le_iff₀ hRp] at hyv
  have hysq : y ^ 2 ≤ v ^ 2 * R ^ 2 := by
    nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (v * R - |y|)]
  have hbR : rescaledDensity b R y ≤ B := by
    dsimp [rescaledDensity]
    calc
      b (y / R) / R ≤ B / R := div_le_div_of_nonneg_right (hb _) hRp.le
      _ ≤ B := (div_le_iff₀ hRp).2 (by nlinarith)
  have hexp : Real.exp (((x - s) ^ 2 + y ^ 2) / 4) ≤
      Real.exp (u ^ 2 / 4 + v ^ 2 * R ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by linarith)
  change 4 * Real.pi * a (x - s - 0) * rescaledDensity b R y *
    Real.exp (((x - s) ^ 2 + y ^ 2) / 4) ≤ _
  rw [sub_zero]
  calc
    _ ≤ 4 * Real.pi * A * B *
        Real.exp (u ^ 2 / 4 + v ^ 2 * R ^ 2 / 4) := by
      apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _) (by positivity))
        hbR (rescaledDensity_nonneg hb0 hRp.le y) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring
end AnalyticMMP.TerminalMetric

namespace AnalyticMMP.TerminalMetric
/-- Compact continuous profiles give a shift-independent exponential bound with quadratic width. -/
theorem exists_uniform_shifted_gaussianProfile_width_bound
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) :
    ∃ K Q : ℝ, 1 ≤ K ∧ 0 ≤ Q ∧ ∀ R : ℝ, 1 ≤ R → ∀ s x y : ℝ,
      0 ≤ gaussianPlaneProfile a (rescaledDensity b R) 0 (x - s, y) ∧
      gaussianPlaneProfile a (rescaledDensity b R) 0 (x - s, y) ≤
        K * Real.exp (Q * R ^ 2) := by
  obtain ⟨A, hA⟩ := hca.exists_bound_of_continuous ha
  obtain ⟨B, hB⟩ := hcb.exists_bound_of_continuous hb
  obtain ⟨u, hu⟩ := hca.isBounded.subset_closedBall 0
  obtain ⟨v, hv⟩ := hcb.isBounded.subset_closedBall 0
  have hsA : ∀ x, a x ≠ 0 → |x| ≤ u := by
    intro x hx
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using
      hu (subset_tsupport a hx)
  have hsB : ∀ x, b x ≠ 0 → |x| ≤ v := by
    intro x hx
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using
      hv (subset_tsupport b hx)
  let K := max 1 (4 * Real.pi * max 0 A * max 0 B * Real.exp (u ^ 2 / 4))
  refine ⟨K, v ^ 2 / 4, le_max_left _ _, by positivity, ?_⟩
  intro R hR s x y
  have hbound := gaussianPlaneProfile_shift_rescaled_bounds
    (le_max_left 0 A) (le_max_left 0 B) ha0 hb0
    (fun t => (le_abs_self (a t)).trans (by simpa only [Real.norm_eq_abs] using hA t)
      |>.trans (le_max_right 0 A))
    (fun t => (le_abs_self (b t)).trans (by simpa only [Real.norm_eq_abs] using hB t)
      |>.trans (le_max_right 0 B))
    hsA hsB hR s x y
  refine ⟨hbound.1, hbound.2.trans ?_⟩
  have heq : v ^ 2 * R ^ 2 / 4 = v ^ 2 / 4 * R ^ 2 := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
end AnalyticMMP.TerminalMetric
