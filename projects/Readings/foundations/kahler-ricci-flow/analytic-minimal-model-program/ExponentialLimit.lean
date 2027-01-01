/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExponentialComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exponential measures with uniformly close logarithms

A multiplicative squeeze works even for tests whose integral has
not yet been shown finite. There is no choice of dominating density.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {h : ℝ}

private theorem exp_integral_le {v u a b : X → ℝ} {r : ℝ}
    (bound : ∀ᵐ x ∂μ, (u x - v x) / (2 * h) ≤ r + (b x - a x) / (2 * h))
    (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂exponentialStep μ h v u ≤
      ENNReal.ofReal (Real.exp r) * ∫⁻ x, f x ∂exponentialStep μ h a b := by
  have le : exponentialStep μ h v u ≤
      ENNReal.ofReal (Real.exp r) • exponentialStep μ h a b := by
    unfold exponentialStep
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_mono ?_
    filter_upwards [bound] with x hx
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos r).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
  simpa only [lintegral_smul_measure, smul_eq_mul] using
    (lintegral_mono' le (le_refl f))

/-- If both old and new values are within d, the ratio of the densities
is between exp(−d/h) and exp(d/h). The conclusion applies to any nonnegative
test. -/
theorem exponentialStep_integral_bounds {v u a b : X → ℝ} {d : ℝ} (hh : 0 < h)
    (hv : ∀ᵐ x ∂μ, |a x - v x| ≤ d) (hu : ∀ x, |b x - u x| ≤ d) (f : X → ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-(d / h))) * ∫⁻ x, f x ∂exponentialStep μ h v u ≤
      ∫⁻ x, f x ∂exponentialStep μ h a b ∧
    ∫⁻ x, f x ∂exponentialStep μ h a b ≤
      ENNReal.ofReal (Real.exp (d / h)) * ∫⁻ x, f x ∂exponentialStep μ h v u := by
  have low : ENNReal.ofReal (Real.exp (-(d / h))) • exponentialStep μ h v u ≤
      exponentialStep μ h a b := by
    unfold exponentialStep
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_mono ?_
    filter_upwards [hv] with x hx
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    field_simp
    linarith [(abs_le.mp hx).2, (abs_le.mp (hu x)).1]
  refine ⟨?_, exp_integral_le ?_ f⟩
  · simpa only [lintegral_smul_measure, smul_eq_mul] using (lintegral_mono' low (le_refl f))
  · filter_upwards [hv] with x hx
    field_simp
    linarith [(abs_le.mp hx).1, (abs_le.mp (hu x)).2]

/-- Uniform errors tending to zero give convergence against every
nonnegative test. In particular the right hand side has a weak limit. -/
theorem exponentialStep_tendsto_integral {v u : X → ℝ} {a b : ℕ → X → ℝ} {d : ℕ → ℝ}
    (hh : 0 < h) (hd : Tendsto d atTop (𝓝 0))
    (hv : ∀ n, ∀ᵐ x ∂μ, |a n x - v x| ≤ d n) (hu : ∀ n x, |b n x - u x| ≤ d n)
    (f : X → ℝ≥0∞) :
    Tendsto (fun n => ∫⁻ x, f x ∂exponentialStep μ h (a n) (b n)) atTop
      (𝓝 (∫⁻ x, f x ∂exponentialStep μ h v u)) := by
  have squeeze {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (I : ℝ≥0∞) :
      Tendsto (fun n => ENNReal.ofReal (Real.exp (r n)) * I) atTop (𝓝 I) := by
    have t : Tendsto (fun n => ENNReal.ofReal (Real.exp (r n))) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp hr)
    simpa using ENNReal.Tendsto.mul_const (b := I) t (Or.inl one_ne_zero)
  have ht : Tendsto (fun n => d n / h) atTop (𝓝 0) := by simpa using hd.div_const h
  have hn : Tendsto (fun n => -(d n / h)) atTop (𝓝 0) := by simpa using ht.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (squeeze hn _) (squeeze ht _)
    (fun n => (exponentialStep_integral_bounds hh (hv n) (hu n) f).1)
    (fun n => (exponentialStep_integral_bounds hh (hv n) (hu n) f).2)

end MeasureTheory
