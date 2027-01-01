/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.RealDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Exponential overlap from a lower density comparison and Jensen -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory

namespace MeasureTheory

/-- A lower exponential comparison for a second density turns the mean
potential under the first probability density into a quantitative overlap.
All exponents are real; the statement does not require a compact space. -/
theorem exponential_overlap_lower_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v f : X → ℝ}
    {c₀ c₁ c₂ α β : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hu : AEMeasurable u μ) (heq : ∀ᵐ x ∂μ, u x = c₀ * Real.exp (-f x))
    (hv : ∀ᵐ x ∂μ, c₁ * Real.exp (-β * f x) ≤ v x)
    [IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (u x)))]
    (hf : Integrable f (μ.withDensity (fun x => ENNReal.ofReal (u x))))
    (he : Integrable (fun x => Real.exp (-(α + β - 1) * f x))
      (μ.withDensity (fun x => ENNReal.ofReal (u x))))
    (hi : Integrable (fun x => (c₂ * Real.exp (-α * f x)) * v x) μ) :
    (c₂ * c₁ / c₀) * Real.exp (-(α + β - 1) *
      (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (u x)))) ≤
        ∫ x, (c₂ * Real.exp (-α * f x)) * v x ∂μ := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (u x))
  have hu0 : 0 ≤ᵐ[μ] u := by
    filter_upwards [heq] with x hx
    rw [hx]
    exact mul_nonneg hc₀.le (Real.exp_pos _).le
  have hJ : Real.exp (-(α + β - 1) * (∫ x, f x ∂ν)) ≤
      ∫ x, Real.exp (-(α + β - 1) * f x) ∂ν := by
    simpa only [integral_const_mul, Function.comp_apply] using
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (by simp) (hf.const_mul (-(α + β - 1))) he
  have hc : 0 ≤ c₂ * c₁ / c₀ := div_nonneg (mul_nonneg hc₂ hc₁) hc₀.le
  apply (mul_le_mul_of_nonneg_left hJ hc).trans
  rw [← integral_const_mul, integral_withDensity_ofReal hu hu0]
  apply integral_mono_ae
    ((integrable_withDensity_ofReal_iff hu hu0).mp (he.const_mul _)) hi
  filter_upwards [heq, hv] with x hx hvx
  calc
    u x * ((c₂ * c₁ / c₀) * Real.exp (-(α + β - 1) * f x)) =
        (c₂ * Real.exp (-α * f x)) * (c₁ * Real.exp (-β * f x)) := by
      rw [hx]
      have hexp : Real.exp (-f x) * Real.exp (-(α + β - 1) * f x) =
          Real.exp (-α * f x) * Real.exp (-β * f x) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (c₂ * c₁) * (Real.exp (-f x) * Real.exp (-(α + β - 1) * f x)) := by
          field_simp
        _ = _ := by rw [hexp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hvx (mul_nonneg hc₂ (Real.exp_pos _).le)

end MeasureTheory
