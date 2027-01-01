/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportTerminalConjugate
import RicciFlow.Bamler.MetricFlow.SupportBoundedHeatExtension

/-!
# Heat duality through intrinsic support

The original heat pairing and the support-valued terminal-probability producer
have the same integrable domain and the same integral. The general statements
retain that integrability premise. For the bounded ambient extension it follows
from boundedness and the existing positive-time regularization, so its duality
requires no additional analytic supplier.
-/

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The exact finite-integral domain of support pairing agrees with that of the
original ambient backward evolution. -/
theorem HeatFlow.integrable_supportTerminal_iff (u : F.HeatFlow) (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ))) :
    Integrable (u.toIntrinsicSupport.value ⟨s, s.property.1⟩)
      ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure ↔
        Integrable (u.value ⟨s, s.property.1⟩)
          (F.kernel ⟨s, s.property.1⟩ t s.property.2.le ∘ₘ μ.toMeasure) :=
  (F.supportFlow_measurableEmbedding ⟨s, s.property.1⟩).integrable_map_iff.symm.trans
    (iff_of_eq (congrArg (fun η : Measure (F.Slice ⟨s, s.property.1⟩) =>
      Integrable (u.value ⟨s, s.property.1⟩) η)
        (F.supportConjugateHeatFlowOfTerminal_map_probability t μ s)))

/-- Integrability of the supported pairing propagates to the prescribed ambient
terminal probability, without a moment or full-support assumption. -/
theorem HeatFlow.integrable_terminal_of_support (u : F.HeatFlow) (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ)))
    (hi : Integrable (u.toIntrinsicSupport.value ⟨s, s.property.1⟩)
      ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure) :
    Integrable (u.value t) μ.toMeasure := by
  have hh := (u.integrable_supportTerminal_iff t μ s).mp hi
  rw [Measure.comp_eq_comp_const_apply] at hh
  have hh' := hh.integral_comp
  simpa only [Kernel.const_apply, ← u.reproduction ⟨s, s.property.1⟩ t s.property.2.le] using hh'

/-- Pairing a forward heat flow with the terminal probability agrees with pairing
its support restriction against the actual strict-past conjugate producer. -/
theorem HeatFlow.integral_eq_supportTerminal (u : F.HeatFlow) (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ)))
    (hi : Integrable (u.toIntrinsicSupport.value ⟨s, s.property.1⟩)
      ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure) :
    (∫ x, u.value t x ∂μ.toMeasure) =
      ∫ y, u.toIntrinsicSupport.value ⟨s, s.property.1⟩ y
        ∂((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure := by
  have hh := (u.integrable_supportTerminal_iff t μ s).mp hi
  have hk := Measure.integral_kernel_comp μ.toMeasure
    (F.kernel ⟨s, s.property.1⟩ t s.property.2.le) (u.value ⟨s, s.property.1⟩) hh
  have he : (∫ x, u.value t x ∂μ.toMeasure) =
      ∫ y, u.value ⟨s, s.property.1⟩ y
        ∂(F.kernel ⟨s, s.property.1⟩ t s.property.2.le ∘ₘ μ.toMeasure) := by
    simpa only [← u.reproduction ⟨s, s.property.1⟩ t s.property.2.le] using hk.symm
  refine he.trans ?_
  refine (congrArg (fun η : Measure (F.Slice ⟨s, s.property.1⟩) =>
    ∫ y, u.value ⟨s, s.property.1⟩ y ∂η)
      (F.supportConjugateHeatFlowOfTerminal_map_probability t μ s)).symm.trans ?_
  exact (F.supportFlow_measurableEmbedding ⟨s, s.property.1⟩).integral_map
    (u.value ⟨s, s.property.1⟩)

/-- The actual bounded ambient extension is dual to the support-valued terminal
producer. The proof supplies integrability from the bound and heat regularization. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_integral_terminal
    (v : F.supportFlow.HeatFlow) (hI : ∀ t : I, ∃ s : I, s < t)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ))) :
    (∫ x, (v.fromIntrinsicSupportOfBounded hI C hb).value t x ∂μ.toMeasure) =
      ∫ y, v.value ⟨s, s.property.1⟩ y
        ∂((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure := by
  let ν : ProbabilityMeasure (F.supportFlow.Slice ⟨s, s.property.1⟩) :=
    (F.supportConjugateHeatFlowOfTerminal t μ).probability s
  obtain ⟨r, hrs⟩ := hI ⟨s, s.property.1⟩
  have hc := v.continuous_value_of_bounded_past F.supportFlow r ⟨s, s.property.1⟩ hrs C (hb r)
  have hi : Integrable (v.value ⟨s, s.property.1⟩)
      ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure :=
    Integrable.of_bound (μ := ν.toMeasure) hc.measurable.aestronglyMeasurable C
      (Eventually.of_forall (hb ⟨s, s.property.1⟩))
  have he := v.toIntrinsicSupport_fromIntrinsicSupportOfBounded hI C hb
  have hi' : Integrable
      ((v.fromIntrinsicSupportOfBounded hI C hb).toIntrinsicSupport.value ⟨s, s.property.1⟩)
      ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure := by
    exact (congrArg (fun w : F.supportFlow.HeatFlow =>
      Integrable (w.value ⟨s, s.property.1⟩)
        ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure) he).mpr hi
  exact ((v.fromIntrinsicSupportOfBounded hI C hb).integral_eq_supportTerminal t μ s hi').trans
    (congrArg (fun w : F.supportFlow.HeatFlow =>
      ∫ y, w.value ⟨s, s.property.1⟩ y
        ∂((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure) he)

end Bamler.MetricFlow
