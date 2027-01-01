/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.WeightedComparison

/-! # Transferring weighted integrals with a finite comparison coefficient -/

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- A nonnegative finite coefficient can be retained explicitly when
transferring a weighted integral. Integrability under the target measure
is part of the conclusion. -/
theorem integrable_and_integral_le_of_le_smul_withDensity {w f : X → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (hf₀ : ∀ x, 0 ≤ f x)
    (hν : ν ≤ ENNReal.ofReal C • μ.withDensity (fun x => ENNReal.ofReal (w x)))
    (hfi : Integrable (fun x => w x * f x) μ) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ C * ∫ x, w x * f x ∂μ := by
  have hν' : ν ≤ μ.withDensity (fun x => ENNReal.ofReal (C * w x)) := by
    have he : μ.withDensity (fun x => ENNReal.ofReal (C * w x)) =
        ENNReal.ofReal C • μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
      calc
        _ = μ.withDensity (ENNReal.ofReal C • fun x => ENNReal.ofReal (w x)) := by
          congr 1
          funext x
          simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hC]
        _ = _ := withDensity_smul _ hw.ennreal_ofReal
    exact hν.trans_eq he.symm
  have hh := integrable_and_integral_le_of_le_withDensity
    (measurable_const.mul hw) (fun x => mul_nonneg hC (hw₀ x)) hf₀ hν'
    (by simpa only [Pi.mul_apply, mul_assoc] using hfi.const_mul C)
  refine ⟨hh.1, ?_⟩
  simpa only [Pi.mul_apply, mul_assoc, integral_const_mul] using hh.2

end MeasureTheory
