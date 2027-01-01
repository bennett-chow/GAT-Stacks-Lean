/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.SmoothProfile
/-! # Exact first and second derivatives of the standard Gaussian quantile -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ProbabilityTheory
/-- The reciprocal-profile first derivative on the open probability interval. -/
theorem hasDerivAt_standardGaussianQuantile {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (gaussianQuantile 0 1) (standardGaussianProfile a)⁻¹ a := by
  simpa only [standardGaussianProfile,ite_eq_left ha] using
    hasDerivAt_gaussianQuantile 0 one_ne_zero ha
/-- The exact second derivative, with no endpoint differentiability asserted. -/
theorem hasDerivAt_deriv_standardGaussianQuantile {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (gaussianQuantile 0 1))
      (gaussianQuantile 0 1 a / standardGaussianProfile a ^ 2) a := by
  have h := (hasDerivAt_standardGaussianProfile ha).inv
    (standardGaussianProfile_pos ha).ne'
  simp only [neg_neg] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
  exact (hasDerivAt_standardGaussianQuantile hu).deriv
end ProbabilityTheory

