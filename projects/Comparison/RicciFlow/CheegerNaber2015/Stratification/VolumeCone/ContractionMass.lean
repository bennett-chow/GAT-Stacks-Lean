/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Recovering the mass of reverse radial witnesses from a sharp contraction comparison. -/
open Set MeasureTheory Filter
open scoped ENNReal
namespace MeasureTheory

/-- If the image of the source measure is dominated by C times target volume,
a measurable test region has preimage mass at least its predicted mass minus
the total mass discrepancy. -/
theorem measureReal_preimage_ge_of_contraction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S T V : Set X} (hS : MeasurableSet S) (hV : MeasurableSet V) (hVT : V ⊆ T)
    (hSf : μ S ≠ ⊤) (hTf : μ T ≠ ⊤) {P : X → X} (hP : AEMeasurable P μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hpush : ∀ e : X → ℝ≥0∞, Measurable e →
      (∫⁻ x in S, e (P x) ∂μ) ≤ ENNReal.ofReal C * ∫⁻ z in T, e z ∂μ) :
    μ.real S - C * (μ.real T - μ.real V) ≤ μ.real (S ∩ P ⁻¹' V) := by
  classical
  let E := P ⁻¹' V
  have hE : NullMeasurableSet E μ := hP.nullMeasurable hV
  have hp := hpush (Vᶜ.indicator (fun _ => 1)) (measurable_const.indicator hV.compl)
  have heq : (fun x => Vᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (P x)) =
      Eᶜ.indicator (fun _ => 1) := by
    funext x
    by_cases hx : P x ∈ V <;> simp [E, hx]
  rw [heq] at hp
  change (∫⁻ x in S, Eᶜ.indicator (1 : X → ℝ≥0∞) x ∂μ) ≤
    ENNReal.ofReal C * ∫⁻ z in T, Vᶜ.indicator (1 : X → ℝ≥0∞) z ∂μ at hp
  rw [lintegral_indicator_one₀ (hE.compl.mono_ac (Measure.restrict_le_self.absolutelyContinuous)),
    Measure.restrict_apply' hS, lintegral_indicator_one hV.compl, Measure.restrict_apply hV.compl,
    inter_comm Eᶜ S, inter_comm Vᶜ T] at hp
  change μ (S \ E) ≤ ENNReal.ofReal C * μ (T \ V) at hp
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top_of_subset sdiff_subset hTf)) hp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hreal
  change μ.real (S \ E) ≤ C * μ.real (T \ V) at hreal
  rw [measureReal_sdiff hVT hV hTf] at hreal
  linarith [measureReal_inter_add_sdiff₀ (μ := μ) (s := S) hE hSf]

end MeasureTheory
