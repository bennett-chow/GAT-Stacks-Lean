/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Nonnegative finite energy in a native kernel-time measure -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Native kernel Tonelli turns an integrable nonnegative energy into a finite
iterated nonnegative integral, without a separate moment assumption. -/
theorem kernel_nonnegative_energy_lintegral_lt_top
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (τ : Measure A) [SFinite τ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (e : A × B → ℝ) (he : Measurable e) (hi : Integrable e (τ ⊗ₘ κ))
    (hn : ∀ z, 0 ≤ e z) :
    (∫⁻ a, ∫⁻ b, ENNReal.ofReal (e (a,b)) ∂κ a ∂τ) < ⊤ := by
  have ht := MeasureTheory.Measure.lintegral_compProd (μ := τ) (κ := κ)
    (ENNReal.measurable_ofReal.comp he)
  have hf : (∫⁻ z, ENNReal.ofReal (e z) ∂(τ ⊗ₘ κ)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mp hi.hasFiniteIntegral
  exact ht.symm.trans_lt hf

end RicciFlow.VolumeDichotomy
