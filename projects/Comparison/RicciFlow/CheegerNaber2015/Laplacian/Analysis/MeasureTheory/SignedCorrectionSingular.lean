/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.MeasureTheory.SignedSingularPart
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Singular variation of a positive measure minus an absolutely continuous correction. -/
noncomputable section
open MeasureTheory
namespace MeasureTheory.Measure
variable {X : Type*} [MeasurableSpace X]
/-- Passing a finite positive measure to the native signed measure preserves
its canonical Lebesgue singular part. -/
theorem singularPart_toSignedMeasure_eq (ν μ : Measure X) [IsFiniteMeasure ν] :
    ν.toSignedMeasure.singularPart μ = (ν.singularPart μ).toSignedMeasure := by
  have hj := toJordanDecomposition_toSignedMeasure_sub (μ := ν) (ν := (0 : Measure X))
  simp only [toSignedMeasure_zero, sub_zero] at hj
  simp only [SignedMeasure.singularPart, hj, jordanDecompositionOfToSignedMeasureSub_posPart,
    jordanDecompositionOfToSignedMeasureSub_negPart, Measure.sub_zero, Measure.zero_sub,
    singularPart_zero, toSignedMeasure_zero, sub_zero]

/-- Removing an absolutely continuous positive correction leaves exactly the
positive measure's singular variation, with no cancellation or sign ambiguity. -/
theorem variation_singularPart_sub_toSignedMeasure_eq
    (ν ρ μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ρ] [SigmaFinite μ]
    (hρ : ρ ≪ μ) :
    ((ν.toSignedMeasure - ρ.toSignedMeasure).singularPart μ).variation = ν.singularPart μ := by
  simp only [SignedMeasure.singularPart_sub, singularPart_toSignedMeasure_eq,
    singularPart_eq_zero_of_ac hρ, toSignedMeasure_zero, sub_zero, variation_toSignedMeasure]
end MeasureTheory.Measure
