/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.DualTransport
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Bamler.MetricFlow.KernelComparison

/-!
# Coherence of the heat and conjugate-heat constructors

The repository has two encodings each of forward heat evolution and of the conjugate heat kernel.

- **Heat:** `boundedHeat`, the one-step operator on bounded continuous functions used for
  transport contraction, and `heatFlowOfInitial`, the heat flow of journal Prop. 3.11.
- **Conjugate heat:** `conjugateHeatKernel`, the kernel rows on the past of a terminal point,
  `conjugateHeatKernelOnPast`, the same rows before a cutoff, and `conjugateHeatFlowOfTerminal`,
  the conjugate heat flow with prescribed terminal data of journal Prop. 3.14.

This file identifies them, so results proved for one constructor apply to the other.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- When `s` is the least time, the forward heat flow with bounded continuous initial data `f`
is the bounded heat operator applied to `f`. -/
theorem heatFlowOfInitial_value_eq_boundedHeat (F : MetricFlow.{u} I) (s : I)
    (hs : ∀ t : I, s ≤ t) (f : F.Slice s →ᵇ ℝ) (t : I) (x : F.Slice t) :
    (heatFlowOfInitial F s hs f f.continuous.measurable ‖f‖ f.norm_coe_le_norm).value t x =
      boundedHeat F s t (hs t) f x := rfl

/-- On the future `I ∩ [s, ∞)` of any time `s`, the forward heat flow with bounded continuous
initial data `f` is the bounded heat operator applied to `f`. -/
theorem heatFlowOfInitial_restrict_value_eq_boundedHeat (F : MetricFlow.{u} I) (s : I)
    (f : F.Slice s →ᵇ ℝ) (t : I) (hst : s ≤ t) (x : F.Slice t) :
    (heatFlowOfInitial (F.restrict (show I ∩ Ici (s : ℝ) ⊆ I from inter_subset_left))
        ⟨s, s.2, mem_Ici.mpr le_rfl⟩ (fun r => r.2.2) f f.continuous.measurable ‖f‖
        f.norm_coe_le_norm).value ⟨t, t.2, hst⟩ x =
      boundedHeat F s t hst f x := rfl

/-- The conjugate heat kernel based at `x` is the conjugate heat flow with terminal data `δₓ`
on the past of `x`. -/
theorem conjugateHeatKernel_eq_ofTerminal (F : MetricFlow.{u} I) (t : I) (x : F.Slice t) :
    F.conjugateHeatKernel t x =
      conjugateHeatFlowOfTerminal (F.restrict (show I ∩ Iic (t : ℝ) ⊆ I from inter_subset_left))
        ⟨t, t.2, mem_Iic.mpr le_rfl⟩ (fun s => s.2.2) (Measure.dirac x).toProbabilityMeasure := by
  apply ConjugateHeatFlow.eq_ofTerminal
  apply ProbabilityMeasure.toMeasure_injective
  change F.kernel t t _ x = Measure.dirac x
  rw [F.kernel_refl, Kernel.id_apply]

/-- With cutoff equal to the terminal time, the kernel rows on the past are the conjugate heat
kernel. -/
theorem conjugateHeatKernelOnPast_self (F : MetricFlow.{u} I) (t : I) (x : F.Slice t) :
    F.conjugateHeatKernelOnPast t t le_rfl x = F.conjugateHeatKernel t x := rfl

end Bamler.MetricFlow
