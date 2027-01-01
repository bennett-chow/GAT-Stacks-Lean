/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Images of exceptional parameter points

A Lipschitz image of the nondifferentiability set is null for Hausdorff measure
in the dimension of the parameter space. This uses the actual Hausdorff Haar
measure on the parameter domain, rather than a doubling assumption on the
spatial image. It does not remove differentiable points of deficient rank.
-/

section

open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

/-- A global Lipschitz parametrization sends its nondifferentiability set to
an actual Hausdorff-null set in the dimension of its parameter space. -/
theorem LipschitzWith.hausdorffMeasure_image_nondifferentiable_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {C : ℝ≥0} (hf : LipschitzWith C f) :
    (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F)
      (f '' {x | ¬DifferentiableAt ℝ f x}) = 0 := by
  have hdiff : ∀ᵐ x ∂(Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E),
      DifferentiableAt ℝ f x := hf.ae_differentiableAt
  have hnull : (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E)
      {x | ¬DifferentiableAt ℝ f x} = 0 := ae_iff.mp hdiff
  apply le_antisymm _ (by positivity)
  calc
    _ ≤ (C : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) *
        (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E)
          {x | ¬DifferentiableAt ℝ f x} :=
      hf.hausdorffMeasure_image_le (Nat.cast_nonneg _) _
    _ = 0 := by rw [hnull, mul_zero]

end

end
