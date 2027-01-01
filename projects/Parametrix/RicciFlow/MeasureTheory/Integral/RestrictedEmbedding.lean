/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integrability under a measurable embedding on the actual measure support -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace MeasureTheory
variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup F]

/-- An injective measurable parametrization on the full measure support gives
integrability equivalence for every input, without an extra measurability premise
on the target input. -/
theorem integrable_map_iff_of_restricted_embedding
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S) (hμ : μ.restrict S = μ)
    {Y : α → β} (hY : AEMeasurable Y μ)
    (he : MeasurableEmbedding (S.domRestrict Y)) (f : β → F) :
    Integrable f (Measure.map Y μ) ↔ Integrable (f ∘ Y) μ := by
  let ν : Measure S := Measure.comap Subtype.val μ
  have hc : Measure.map (Subtype.val : S → α) ν = μ :=
    (map_comap_subtype_coe hS μ).trans hμ
  have hm : Measure.map (S.domRestrict Y) ν = Measure.map Y μ := by
    have hY' : AEMeasurable Y (Measure.map (Subtype.val : S → α) ν) := by rwa [hc]
    change Measure.map (Y ∘ (Subtype.val : S → α)) ν = Measure.map Y μ
    rw [← AEMeasurable.map_map_of_aemeasurable hY'
      (MeasurableEmbedding.subtype_coe hS).measurable.aemeasurable, hc]
  rw [← hm, he.integrable_map_iff, ← hc,
    (MeasurableEmbedding.subtype_coe hS).integrable_map_iff]
  rfl

end MeasureTheory
