/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanGaussianVariation
import RicciFlow.Probability.Gaussian.L1PoincareSharpness

/-! # Native Euclidean heat-kernel witnesses for L1 optimality

At every positive gap the actual one-dimensional heat-kernel probability rules
out every smaller nonnegative Poincare coefficient, using smooth bounded test
functions with integrable derivatives. This is a noncompact model witness and
does not assert existence of a compact evolving heat kernel.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace ProbabilityTheory

/-- Every valid first-moment Poincare coefficient for the actual one-dimensional
Euclidean heat probability is at least the sharp heat-scale constant. -/
theorem euclidean_heatKernel_l1_poincare_constant_lower_bound
    (τ : ℝ) (hτ : 0 < τ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      Integrable (deriv f) (euclideanHeatKernelProbability τ hτ 0) →
      (∫ x, |f x-∫ y, f y ∂euclideanHeatKernelProbability τ hτ 0|
        ∂euclideanHeatKernelProbability τ hτ 0) ≤
        C*(∫ x, |deriv f x| ∂euclideanHeatKernelProbability τ hτ 0)) :
    Real.sqrt (Real.pi*τ) ≤ C := by
  have hv : (2*τ).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (show 0 < 2*τ by positivity)).ne'
  have he : (euclideanHeatKernelProbability τ hτ 0 : Measure ℝ) =
      gaussianReal 0 (2*τ).toNNReal := by
    rw [euclideanHeatKernelProbability_eq_gaussian]
    rfl
  rw [he] at hbound
  have h := gaussian_l1_poincare_constant_lower_bound hv hC hbound
  rw [Real.coe_toNNReal (2*τ) (by positivity)] at h
  have hs : Real.sqrt (2*Real.pi*(2*τ))/2 = Real.sqrt (Real.pi*τ) := by
    rw [show 2*Real.pi*(2*τ)=4*(Real.pi*τ) by ring,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rwa [hs] at h

/-- Any smaller nonnegative coefficient fails for a smooth bounded test function
with an integrable derivative under the native heat-kernel probability. -/
theorem exists_euclidean_heatKernel_l1_counterexample
    (τ : ℝ) (hτ : 0 < τ) {C : ℝ} (hC : 0 ≤ C)
    (hlt : C < Real.sqrt (Real.pi * τ)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      Integrable (deriv f) (euclideanHeatKernelProbability τ hτ 0) ∧
      C*(∫ x, |deriv f x| ∂euclideanHeatKernelProbability τ hτ 0) <
        (∫ x, |f x-∫ y, f y ∂euclideanHeatKernelProbability τ hτ 0|
          ∂euclideanHeatKernelProbability τ hτ 0) := by
  by_contra! hn
  exact (not_le_of_gt hlt)
    (euclidean_heatKernel_l1_poincare_constant_lower_bound τ hτ hC hn)

end ProbabilityTheory
