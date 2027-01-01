/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.TranslationProduct
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Original product measures give invariant maps and transport through actual homeomorphisms. -/
noncomputable section
namespace MeasureTheory.Measure
open Set Metric
open scoped ENNReal

/-- A real product with an s-finite transverse measure is invariant under
real translations. -/
theorem map_real_translation_eq_of_product
    {Y : Type*} [MeasurableSpace Y]
    (μ : Measure (ℝ × Y)) (η : Measure Y) [SFinite η]
    (hprod : μ = volume.prod η) (t : ℝ) :
    μ.map (fun x => (t + x.1, x.2)) = μ := by
  have hh := (measurePreserving_add_left (volume : Measure ℝ) t).prod
    (MeasurePreserving.id η)
  rw [hprod]
  simpa only [Prod.map_def, id_eq] using hh.map_eq

/-- Conjugating an invariant measurable map through an actual homeomorphism
preserves the same original measure. -/
theorem map_eq_of_homeomorph_conjugate
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) (h : X ≃ₜ Y) (T : X → X) (S : Y → Y)
    (hT : Measurable T) (hS : Measurable S)
    (hc : h ∘ T = S ∘ h) (hinv : (μ.map h).map S = μ.map h) :
    μ.map T = μ := by
  apply h.toMeasurableEquiv.measurableEmbedding.map_injective
  change (μ.map T).map h = μ.map h
  rw [Measure.map_map h.continuous.measurable hT, hc,
    ← Measure.map_map hS h.continuous.measurable, hinv]
end MeasureTheory.Measure
