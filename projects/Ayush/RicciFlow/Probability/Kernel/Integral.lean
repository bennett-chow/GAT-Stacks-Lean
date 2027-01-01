/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Integration against kernel mixtures -/
open MeasureTheory ProbabilityTheory
namespace MeasureTheory.Measure
/-- Integration against a kernel mixture is the iterated integral, under the exact
integrability hypothesis on the mixture. -/
theorem integral_kernel_comp {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (κ : Kernel X Y) (f : Y → E)
    (hf : Integrable f (κ ∘ₘ μ)) :
    (∫ y, f y ∂κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact Kernel.integral_comp hf
end MeasureTheory.Measure
