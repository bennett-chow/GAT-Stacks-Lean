/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Actual Gaussian invariance under normalized affine mixing -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Mixing two independent standard Gaussians with coefficients whose squares
sum to one gives the same standard Gaussian. Negative coefficients are allowed. -/
theorem stdGaussian_map_mix {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z : E × E => a • z.1 + b • z.2) =
      stdGaussian E := by
  let L : E × E →L[ℝ] E :=
    a • ContinuousLinearMap.fst ℝ E E + b • ContinuousLinearMap.snd ℝ E E
  change ((stdGaussian E).prod (stdGaussian E)).map L = stdGaussian E
  apply Measure.ext_of_charFunDual
  ext A
  rw [charFunDual_map, charFunDual_prod]
  have hleft : (A.comp L).comp (ContinuousLinearMap.inl ℝ E E) = a • A := by
    ext x
    simp [L]
  have hright : (A.comp L).comp (ContinuousLinearMap.inr ℝ E E) = b • A := by
    ext x
    simp [L]
  rw [hleft, hright, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, ← Complex.exp_add]
  congr 1
  have hs (c : ℝ) : (‖c • A‖ : ℂ) ^ 2 = (c : ℂ) ^ 2 * (‖A‖ : ℂ) ^ 2 := by
    norm_cast
    simp [norm_smul, mul_pow]
  rw [hs a, hs b]
  have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  linear_combination -(‖A‖ : ℂ) ^ 2 / 2 * hc

end RicciFlow.Analysis.Gaussian
