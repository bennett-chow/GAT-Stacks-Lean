/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Density difference under a common reference

The actual L1 Radon--Nikodym difference equals the integral of the two
density differences with respect to a common dominating reference.
The chain rule avoids division by densities that can vanish.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace MeasureTheory
/-- The actual L1 density difference is independent of a dominating sigma-finite reference. -/
theorem integral_abs_rnDeriv_sub_one_eq_common_reference
    {Ω : Type*} [MeasurableSpace Ω] {μ ν κ : Measure Ω}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ]
    (hμν : μ ≪ ν) (hνκ : ν ≪ κ) :
    (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) =
      ∫ x, |(μ.rnDeriv κ x).toReal - (ν.rnDeriv κ x).toReal| ∂κ := by
  rw [← integral_toReal_rnDeriv_mul hνκ]
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := κ) hμν] with x hx
  have ht := congrArg ENNReal.toReal hx
  simp only [Pi.mul_apply, ENNReal.toReal_mul] at ht
  rw [← ht]
  have halg : (μ.rnDeriv ν x).toReal * (ν.rnDeriv κ x).toReal -
      (ν.rnDeriv κ x).toReal =
      ((μ.rnDeriv ν x).toReal - 1) * (ν.rnDeriv κ x).toReal := by ring
  rw [halg, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  ring
end MeasureTheory
