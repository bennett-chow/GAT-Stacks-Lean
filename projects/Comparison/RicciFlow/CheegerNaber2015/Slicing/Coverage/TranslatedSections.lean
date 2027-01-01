/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure

/-!
# Averaging translated missing sets

A uniform bound for each direction gives a Lebesgue-volume bound for the
missing values. The family of flow maps need only be constructed separately
for each direction.
-/

open Set MeasureTheory Function
open scoped ENNReal

namespace MeasureTheory

/-- Tonelli's theorem for a missing target set. Each point of the source
sees the whole missing set through the permitted directions, and each
direction sees at most mass `b` of initial points whose translate is missed. -/
theorem measure_mul_le_of_translated_sections {X E : Type*} [MeasurableSpace X]
    [AddGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (μ : Measure X) [SFinite μ] (ν : Measure E) [SFinite ν] [ν.IsAddLeftInvariant]
    {u : X → E} (hu : Measurable u) {V S : Set E} (hV : MeasurableSet V)
    (hS : MeasurableSet S) {b : ℝ≥0∞}
    (hvis : ∀ᵐ x ∂μ, (fun v => u x + v) ⁻¹' S ⊆ V)
    (hmiss : ∀ v ∈ V, μ ((fun x => u x + v) ⁻¹' S) ≤ b) :
    μ univ * ν S ≤ ν V * b := by
  classical
  let f : X → E → ℝ≥0∞ := fun x v => S.indicator (fun _ => 1) (u x + v)
  have hf : Measurable (uncurry f) :=
    (measurable_const.indicator hS).comp ((hu.comp measurable_fst).add measurable_snd)
  have he : ∀ᵐ x ∂μ, (∫⁻ v in V, f x v ∂ν) = ν S := by
    filter_upwards [hvis] with x hx
    let T := (fun v => u x + v) ⁻¹' S
    have hT : MeasurableSet T := hS.preimage (measurable_const.add measurable_id)
    have hfun : f x = T.indicator 1 := by
      funext v
      by_cases hv : u x + v ∈ S <;> simp [f, T, hv]
    rw [hfun, lintegral_indicator_one hT, Measure.restrict_apply hT, inter_eq_left.mpr hx]
    exact measure_preimage_add ν (u x) S
  calc
    μ univ * ν S = ∫⁻ _ : X, ν S ∂μ := by simp [mul_comm]
    _ = ∫⁻ x, ∫⁻ v in V, f x v ∂ν ∂μ := (lintegral_congr_ae he).symm
    _ = ∫⁻ v in V, ∫⁻ x, f x v ∂μ ∂ν := lintegral_lintegral_swap hf.aemeasurable
    _ ≤ ∫⁻ _ in V, b ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hV] with v hv
      let T := (fun x => u x + v) ⁻¹' S
      have hT : MeasurableSet T := hS.preimage (hu.add measurable_const)
      have hfun : (fun x => f x v) = T.indicator 1 := by
        funext x
        by_cases hx : u x + v ∈ S <;> simp [f, T, hx]
      rw [hfun, lintegral_indicator_one hT]
      exact hmiss v hv
    _ = ν V * b := by simp [mul_comm]

end MeasureTheory
