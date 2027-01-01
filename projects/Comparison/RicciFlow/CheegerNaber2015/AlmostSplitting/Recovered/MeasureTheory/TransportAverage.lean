/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

/-! Space-time averages and actual good starting points under restricted measure transport. -/
open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
  {μ : Measure X} {ν : Measure T} [SFinite μ] [SFinite ν]

/-- Restricted measure preservation and image containment bound the actual
space-time integral along the maps by the ambient spatial integral. -/
theorem setLIntegral_setLIntegral_comp_le_of_measurePreserving
    {A B : Set X} {J : Set T} (hJ : MeasurableSet J)
    (Φ : T → X → X) (hΦ : Measurable (fun p : T × X => Φ p.1 p.2))
    (hmp : ∀ t ∈ J, MeasurePreserving (Φ t) (μ.restrict A) (μ.restrict (Φ t '' A)))
    (himage : ∀ t ∈ J, Φ t '' A ⊆ B)
    (G : X → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x in A, ∫⁻ t in J, G (Φ t x) ∂ν ∂μ) ≤ ν J * ∫⁻ y in B, G y ∂μ := by
  have hjoint : Measurable (fun p : X × T => G (Φ p.2 p.1)) :=
    hG.comp (hΦ.comp measurable_swap)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  calc
    _ ≤ ∫⁻ _t in J, ∫⁻ y in B, G y ∂μ ∂ν := by
      apply setLIntegral_mono' hJ
      intro t ht
      rw [(hmp t ht).lintegral_comp hG]
      exact lintegral_mono_set (himage t ht)
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- Positive finite initial mass supplies an actual starting point whose
accumulated error is at most the transported space-time average. -/
theorem exists_mem_setLIntegral_comp_le_of_measurePreserving
    {A B : Set X} {J : Set T} (hA0 : μ A ≠ 0) (hAfin : μ A ≠ (∞ : ℝ≥0∞))
    (hJ : MeasurableSet J)
    (Φ : T → X → X) (hΦ : Measurable (fun p : T × X => Φ p.1 p.2))
    (hmp : ∀ t ∈ J, MeasurePreserving (Φ t) (μ.restrict A) (μ.restrict (Φ t '' A)))
    (himage : ∀ t ∈ J, Φ t '' A ⊆ B)
    (G : X → ℝ≥0∞) (hG : Measurable G) :
    ∃ x ∈ A, (∫⁻ t in J, G (Φ t x) ∂ν) ≤
      (μ A)⁻¹ * ν J * ∫⁻ y in B, G y ∂μ := by
  have hcost : Measurable (fun x => ∫⁻ t in J, G (Φ t x) ∂ν) :=
    (hG.comp (hΦ.comp measurable_swap)).lintegral_prod_right'
  obtain ⟨x, hx, hb⟩ := exists_le_setLAverage hA0 hAfin hcost.aemeasurable
  refine ⟨x, hx, hb.trans ?_⟩
  rw [setLAverage_eq, div_eq_mul_inv, mul_comm _ (μ A)⁻¹]
  have hh := setLIntegral_setLIntegral_comp_le_of_measurePreserving
    (μ := μ) (ν := ν) hJ Φ hΦ hmp himage G hG
  simpa only [mul_assoc] using mul_le_mul' (le_refl (μ A)⁻¹) hh
end MeasureTheory
