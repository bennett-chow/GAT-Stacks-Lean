/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-! # Absolute continuity and full outer probability -/
open Set
namespace MeasureTheory
/-- Absolute continuity transfers full outer probability, even for a set that is not
measurable. -/
theorem prob_eq_one_of_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) {A : Set X} (hμ : μ A = 1) : ν A = 1 := by
  have hμT : μ (toMeasurable ν A) = 1 := by
    apply le_antisymm (prob_le_one)
    rw [← hμ]
    exact measure_mono (subset_toMeasurable ν A)
  have hνTc : ν (toMeasurable ν A)ᶜ = 0 :=
    hνμ ((prob_compl_eq_zero_iff (measurableSet_toMeasurable ν A)).mpr hμT)
  have hνT := (prob_compl_eq_zero_iff (measurableSet_toMeasurable ν A)).mp hνTc
  simpa only [measure_toMeasurable] using hνT

end MeasureTheory
