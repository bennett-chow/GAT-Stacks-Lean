/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Native Jordan differences for sigma-finite measures. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory.Measure
variable {X : Type*} [MeasurableSpace X]

/-- The two native positive differences of sigma-finite measures are mutually
singular, without requiring either measure to have finite total mass. -/
theorem mutuallySingular_sub_of_sigmaFinite (μ ν : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] : (μ - ν) ⟂ₘ (ν - μ) := by
  apply mutuallySingular_of_disjoint
  rw [disjoint_iff]
  let ρ := (μ - ν) ⊓ (ν - μ)
  have hz (n : ℕ) : ρ (spanningSets (μ + ν) n) = 0 := by
    let S := spanningSets (μ + ν) n
    have hS : MeasurableSet S := measurableSet_spanningSets (μ + ν) n
    let : IsFiniteMeasure (μ.restrict S) := ⟨by
      rw [restrict_apply_univ]
      exact (Measure.le_add_right le_rfl S).trans_lt (measure_spanningSets_lt_top (μ + ν) n)⟩
    let : IsFiniteMeasure (ν.restrict S) := ⟨by
      rw [restrict_apply_univ]
      exact (Measure.le_add_left le_rfl S).trans_lt (measure_spanningSets_lt_top (μ + ν) n)⟩
    have hsing : (μ.restrict S - ν.restrict S) ⟂ₘ (ν.restrict S - μ.restrict S) :=
      mutually_singular_measure_sub
    have h1 : ρ.restrict S ≤ μ.restrict S - ν.restrict S := by
      rw [← restrict_sub_eq_restrict_sub_restrict hS]
      exact restrict_mono Subset.rfl inf_le_left
    have h2 : ρ.restrict S ≤ ν.restrict S - μ.restrict S := by
      rw [← restrict_sub_eq_restrict_sub_restrict hS]
      exact restrict_mono Subset.rfl inf_le_right
    have hle := le_inf h1 h2
    rw [hsing.disjoint.eq_bot] at hle
    exact restrict_eq_zero.mp (le_antisymm hle bot_le)
  have hρ : ρ univ = 0 := by
    rw [← iUnion_spanningSets (μ + ν)]
    exact measure_iUnion_null hz
  exact measure_univ_eq_zero.mp hρ
end MeasureTheory.Measure
