/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.CDF
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smoothness of the actual Gaussian density and nondegenerate CDF

These are the scalar composition interfaces used when Gaussian noise is added
to smooth data on a manifold. The CDF is the actual probability CDF.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff NNReal

namespace ProbabilityTheory

/-- The actual Gaussian density is smooth, including its totalized zero-variance value. -/
theorem contDiff_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    ContDiff ℝ ∞ (gaussianPDFReal m v) := by
  unfold gaussianPDFReal
  fun_prop

/-- The nondegenerate Gaussian CDF is smooth on the whole real line. -/
theorem contDiff_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ContDiff ℝ ∞ (cdf (gaussianReal m v)) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_cdf_gaussianReal m hv x).differentiableAt, ?_⟩
  have hd : deriv (cdf (gaussianReal m v)) = gaussianPDFReal m v :=
    funext (fun x => (hasDerivAt_cdf_gaussianReal m hv x).deriv)
  rw [hd]
  exact contDiff_gaussianPDFReal m v

end ProbabilityTheory
