/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration under dominated marginals

These lemmas pass endpoint costs and nonnegative spacetime actions from a
trajectory measure to dominating marginals. They do not construct that measure.
The action theorem uses extended nonnegative integrals and allows infinite costs.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory
variable {C Z : Type*} [MeasurableSpace C] [MeasurableSpace Z]
  {μ : Measure C} {ν : Measure Z} {e : C → Z} {f : Z → ℝ}

/-- Nonnegative costs decrease under domination of the pushforward measure. -/
theorem integral_comp_le_of_map_le
    (he : AEMeasurable e μ) (hdom : Measure.map e μ ≤ ν)
    (hf : Integrable f ν) (hn : 0 ≤ᵐ[ν] f) :
    ∫ c, f (e c) ∂μ ≤ ∫ z, f z ∂ν := by
  have hm := hf.mono_measure hdom
  rw [← integral_map he hm.aestronglyMeasurable]
  exact integral_mono_measure hdom hn hf

/-- Integrability passes to a measurable pullback with dominated pushforward. -/
theorem integrable_comp_of_map_le
    (he : AEMeasurable e μ) (hdom : Measure.map e μ ≤ ν)
    (hf : Integrable f ν) : Integrable (f ∘ e) μ :=
  (hf.mono_measure hdom).comp_aemeasurable he
end MeasureTheory

namespace MeasureTheory
/-- Tonelli and dominated time marginals bound the full nonnegative action. -/
theorem lintegral_action_le_of_marginals_le
    {C T Z : Type*} [MeasurableSpace C] [MeasurableSpace T] [MeasurableSpace Z]
    {μ : Measure C} {τ : Measure T} [SFinite μ] [SFinite τ]
    {ν : T → Measure Z} {e : T → C → Z} {f : T → Z → ℝ≥0∞}
    (hjoint : AEMeasurable (fun p : C × T => f p.2 (e p.2 p.1)) (μ.prod τ))
    (he : ∀ᵐ t ∂τ, AEMeasurable (e t) μ)
    (hdom : ∀ᵐ t ∂τ, Measure.map (e t) μ ≤ ν t)
    (hf : ∀ᵐ t ∂τ, AEMeasurable (f t) (ν t)) :
    (∫⁻ c, ∫⁻ t, f t (e t c) ∂τ ∂μ) ≤ ∫⁻ t, ∫⁻ z, f t z ∂ν t ∂τ := by
  rw [lintegral_lintegral_swap hjoint]
  apply lintegral_mono_ae
  filter_upwards [he, hdom, hf] with t het hdomt hft
  rw [← lintegral_map' (hft.mono_measure hdomt) het]
  exact lintegral_mono' hdomt le_rfl
end MeasureTheory

