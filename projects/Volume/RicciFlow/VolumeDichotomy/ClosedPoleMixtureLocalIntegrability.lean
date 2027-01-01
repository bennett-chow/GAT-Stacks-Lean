/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedConjugateEquationForPoleMixtures

/-! # From slice mass to local spacetime integrability over the later poles -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {V P : Type*} [MeasurableSpace P] [MeasurableSpace V]

/-- A spatial integral bound on each time slice of a finite time window supplies joint
integrability over any subset of the window and a finite law of later poles. -/
theorem integrable_pole_mixture_of_window_slice_mass
    (poles : Measure P) [IsFiniteMeasure poles] (ν : Measure V) [SFinite ν]
    (u : P → ℝ × V → ℝ) (joint : Measurable (Function.uncurry u))
    {J : Set ℝ} (finite : volume J < ⊤) {D : Set V}
    {K : Set (ℝ × V)} (inside : K ⊆ J ×ˢ D)
    {C : ℝ≥0∞} (bound : C < ⊤)
    (mass : ∀ᵐ p ∂poles, ∀ᵐ t ∂(volume.restrict J),
      ∫⁻ y in D, ‖u p (t, y)‖ₑ ∂ν ≤ C) :
    Integrable (Function.uncurry u) (poles.prod (((volume : Measure ℝ).prod ν).restrict K)) := by
  have hwin : ∀ᵐ p ∂poles,
      ∫⁻ z, ‖u p z‖ₑ ∂(volume.restrict J).prod (ν.restrict D) ≤ C * volume J := by
    filter_upwards [mass] with p hp
    rw [lintegral_prod _ (joint.of_uncurry_left.enorm.aemeasurable)]
    exact (lintegral_mono_ae hp).trans_eq (setLIntegral_const J C)
  have hint : Integrable (Function.uncurry u)
      (poles.prod ((volume.restrict J).prod (ν.restrict D))) := by
    refine ⟨joint.aestronglyMeasurable,?_⟩
    change (∫⁻ z : P × (ℝ × V), ‖Function.uncurry u z‖ₑ
      ∂poles.prod ((volume.restrict J).prod (ν.restrict D))) < ⊤
    rw [lintegral_prod _ joint.enorm.aemeasurable]
    apply (lintegral_mono_ae hwin).trans_lt
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top bound finite) (measure_lt_top _ _)
  rw [Measure.prod_restrict] at hint
  exact hint.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono inside le_rfl))

end RicciFlow.VolumeDichotomy
