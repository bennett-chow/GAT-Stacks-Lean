/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transferring integrability under weighted measure domination

The measure comparison in Bamler III, `Prop_inheriting_bounds`, is used to
transfer weighted integral estimates. The real integral comparison below
also proves integrability under the smaller measure, avoiding the totalized
value of a divergent Bochner integral.
-/

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- A finite weighted nonnegative integral controls the integral under any
measure dominated by the weighted measure. -/
theorem integrable_and_integral_le_of_le_withDensity {w f : X → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (hf₀ : ∀ x, 0 ≤ f x)
    (hν : ν ≤ μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
    (hfi : Integrable (fun x ↦ w x * f x) μ) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ ∫ x, w x * f x ∂μ := by
  have hwf : Integrable f (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) := by
    apply (integrable_withDensity_iff hw.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))).mpr
    simpa only [ENNReal.toReal_ofReal (hw₀ _), mul_comm] using hfi
  refine ⟨hwf.mono_measure hν, ?_⟩
  calc
    (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) :=
      integral_mono_measure hν (Filter.Eventually.of_forall hf₀) hwf
    _ = ∫ x, w x * f x ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
        (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
      simp only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul]

end MeasureTheory
