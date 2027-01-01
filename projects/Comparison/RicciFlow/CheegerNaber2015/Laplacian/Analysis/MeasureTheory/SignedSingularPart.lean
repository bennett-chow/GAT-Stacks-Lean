/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue

/-! An absolutely continuous negative Jordan part forces a nonnegative singular part. -/
noncomputable section
open MeasureTheory
namespace MeasureTheory.SignedMeasure
variable {X : Type*} [MeasurableSpace X]

/-- A signed measure whose negative Jordan part is absolutely continuous has a
nonnegative canonical singular part on every measurable set. -/
theorem singularPart_nonneg_of_negPart_absolutelyContinuous
    (σ : SignedMeasure X) (μ : Measure X)
    (h : σ.toJordanDecomposition.negPart ≪ μ) (s : Set X) :
    0 ≤ σ.singularPart μ s := by
  simp only [singularPart, Measure.singularPart_eq_zero_of_ac h,
    Measure.toSignedMeasure_zero, sub_zero]
  rw [Measure.toSignedMeasure_apply]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_refl 0
end MeasureTheory.SignedMeasure
