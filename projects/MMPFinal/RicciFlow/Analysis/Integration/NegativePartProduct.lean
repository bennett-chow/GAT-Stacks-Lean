/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From a finite product residual to iterated negative-part mass

The full L1 product budget controls the iterated negative-part integral
used in characteristic killing. Actual integrability supplies Tonelli's
measurability hypothesis and the real-to-extended-integral identity.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
/-- The iterated negative-part mass is bounded by the finite product L1 residual. -/
theorem lintegral_negativePart_prod_le_integral_abs
    {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {τ : Measure T} {μ : Measure Ω} [SFinite μ]
    {r : T × Ω → ℝ} (hr : Integrable r (τ.prod μ)) :
    (∫⁻ t, ∫⁻ x, ENNReal.ofReal (max (-r (t, x)) 0) ∂μ ∂τ) ≤
      ENNReal.ofReal (∫ p, |r p| ∂τ.prod μ) := by
  calc
    _ ≤ ∫⁻ t, ∫⁻ x, ENNReal.ofReal |r (t, x)| ∂μ ∂τ := by
      apply lintegral_mono
      intro t
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact max_le (neg_le_abs _) (abs_nonneg _)
    _ = ∫⁻ p, ENNReal.ofReal |r p| ∂τ.prod μ := by
      rw [lintegral_prod _ hr.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hr.abs
      (Filter.Eventually.of_forall fun p => abs_nonneg (r p))).symm
end MeasureTheory

