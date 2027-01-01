/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.AffineDistributions
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Exact first-Wasserstein distance for unequal isotropic Gaussian scales

The measures are the actual affine pushforwards of the standard Gaussian.
Their means may differ, and the smaller variance may vanish. Optimality follows
from a radial Lipschitz calibration, rather than an assumption that the
common-input coupling minimizes transport cost.
-/

set_option autoImplicit false
open MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal

namespace ProbabilityTheory

/-- Exact Gaussian transport at unequal nonnegative standard deviations.
This is valid in every finite dimension, including dimension zero. -/
theorem wassersteinOnePrimal_gaussian_affine_unequal_scales
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m₁ m₂ : E) {s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) (hs : s₂ < s₁) :
    wassersteinOnePrimal
      ((stdGaussian E).toProbabilityMeasure.map (fun x => m₁ + s₁ • x))
      ((stdGaussian E).toProbabilityMeasure.map (fun x => m₂ + s₂ • x)) =
        ∫⁻ x, ENNReal.ofReal ‖(m₁ - m₂) + (s₁ - s₂) • x‖ ∂stdGaussian E := by
  exact wassersteinOnePrimal_map_affine_smul_eq
    (stdGaussian E).toProbabilityMeasure m₁ m₂ hs₂ hs (by
      change Integrable id (stdGaussian E)
      exact IsGaussian.integrable_id)

end ProbabilityTheory
