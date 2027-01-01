/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
/-! # Bounded measurable representatives
Clip a strongly measurable representative to preserve the given real bound.
-/
open Filter
namespace MeasureTheory
/-- A bounded almost-everywhere strongly measurable real function has a bounded
measurable representative. -/
theorem exists_bounded_measurable_ae_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, ‖g x‖ ≤ C) ∧ f =ᵐ[μ] g := by
  let g : X → ℝ := fun x => max (-C) (min C (hf.mk f x))
  refine ⟨g, measurable_const.max (measurable_const.min hf.measurable_mk), ?_, ?_⟩
  · intro x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hf.ae_eq_mk] with x hx
    have hfx := abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x)
    dsimp [g]
    rw [← hx, min_eq_right hfx.2, max_eq_right hfx.1]

end MeasureTheory
