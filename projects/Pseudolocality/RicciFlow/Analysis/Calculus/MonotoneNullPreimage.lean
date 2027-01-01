/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Derivatives above a null set of values

One-dimensional monotone change of variables makes the derivative vanish almost
everywhere on the preimage of a null set. This includes jump and plateau values
and supports radial rearrangement arguments without a general coarea theorem.
-/

namespace RicciFlow.Analysis

open MeasureTheory Set
open scoped ENNReal

/-- An antitone real function has derivative zero almost everywhere above a
measurable null set of values. No continuity or Lipschitz hypothesis is needed;
Lean’s total derivative is zero at nondifferentiability points. -/
theorem antitone_ae_deriv_eq_zero_on_preimage_null
    {f : ℝ → ℝ} (hf : Antitone f) {N : Set ℝ}
    (hN : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ x ∂volume, f x ∈ N → deriv f x = 0 := by
  let S : Set ℝ := f ⁻¹' N ∩ {x | DifferentiableAt ℝ f x}
  have hS : MeasurableSet S :=
    (hN.preimage hf.measurable).inter (measurableSet_of_differentiableAt ℝ f)
  have himage : volume (f '' S) = 0 :=
    measure_mono_null (by rintro y ⟨x, hx, rfl⟩; exact hx.1) hN0
  have hint : (∫⁻ x in S, ENNReal.ofReal (-deriv f x)) = 0 := by
    rw [lintegral_deriv_eq_volume_image_of_antitoneOn hS
      (fun x hx => hx.2.hasDerivAt.hasDerivWithinAt) (hf.antitoneOn S), himage]
  have hae := (setLIntegral_eq_zero_iff hS
    (measurable_deriv f).neg.ennreal_ofReal).mp hint
  filter_upwards [hae] with x hx hfx
  by_cases hdiff : DifferentiableAt ℝ f x
  · have hzero := hx ⟨hfx, hdiff⟩
    have hnonneg : 0 ≤ deriv f x := neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hzero)
    exact le_antisymm hf.deriv_nonpos hnonneg
  · exact deriv_zero_of_not_differentiableAt hdiff

end RicciFlow.Analysis
