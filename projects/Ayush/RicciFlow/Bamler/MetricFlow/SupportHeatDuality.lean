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

/-- A bound on the earlier support slice supplies integrability of the actual
terminal-probability pairing. Rowwise integrability and common absolute
continuity suffice even if that slice is the first time and is not measurable
as a global function. -/
theorem HeatFlow.integrable_supportTerminal_of_bound (u : F.HeatFlow) (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ)))
    (C : ℝ≥0) (hb : ∀ x, ‖u.toIntrinsicSupport.value ⟨s, s.property.1⟩ x‖ ≤ C) :
    Integrable (u.toIntrinsicSupport.value ⟨s, s.property.1⟩)
      ((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure := by
  apply (u.integrable_supportTerminal_iff t μ s).mpr
  obtain ⟨x, _⟩ := (Eventually.of_forall (fun _ : F.Slice t => True.intro) :
    ∀ᵐ _ ∂μ.toMeasure, True).exists
  have ha := Measure.absolutelyContinuous_comp_of_forall_rows μ.toMeasure
    (F.kernel ⟨s, s.property.1⟩ t s.property.2.le)
    (fun y => F.kernel_absolutelyContinuous ⟨s, s.property.1⟩ t s.property.2 y x)
  have hm := (u.integrable ⟨s, s.property.1⟩ t s.property.2.le x).aestronglyMeasurable.mono_ac ha
  have hs : ∀ᵐ y ∂(F.kernel ⟨s, s.property.1⟩ t s.property.2.le ∘ₘ μ.toMeasure),
      y ∈ F.sliceSupport ⟨s, s.property.1⟩ := by
    rw [← F.kernel_comp_support_of_ne_zero ⟨s, s.property.1⟩ t s.property.2 μ.toMeasure]
    exact Measure.support_mem_ae
  apply Integrable.of_bound hm C
  filter_upwards [hs] with y hy
  exact hb ⟨y, hy⟩

/-- The arbitrary-time bounded extension is dual to the actual support-valued
terminal-probability producer. The earlier time may be the initial time; its
integrability is derived without assuming global measurability of initial data. -/
theorem HeatFlow.boundedAmbientExtension_integral_terminal
    (v : F.supportFlow.HeatFlow) (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C)
    (t : I) (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ))) :
    (∫ x, (v.boundedAmbientExtension C hb).value t x ∂μ.toMeasure) =
      ∫ y, v.value ⟨s, s.property.1⟩ y
        ∂((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure := by
  have he := v.toIntrinsicSupport_boundedAmbientExtension C hb
  have hi := (v.boundedAmbientExtension C hb).integrable_supportTerminal_of_bound t μ s C
    (fun x => v.boundedAmbientExtension_bound C hb ⟨s, s.property.1⟩ x.val)
  exact ((v.boundedAmbientExtension C hb).integral_eq_supportTerminal t μ s hi).trans
    (congrArg (fun w : F.supportFlow.HeatFlow =>
      ∫ y, w.value ⟨s, s.property.1⟩ y
        ∂((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure) he)

/-- The actual bounded ambient extension is dual to the support-valued terminal
producer. The proof supplies integrability from the bound and heat regularization. -/
theorem HeatFlow.fromIntrinsicSupportOfBounded_integral_terminal
    (v : F.supportFlow.HeatFlow) (hI : ∀ t : I, ∃ s : I, s < t)
    (C : ℝ≥0) (hb : ∀ t x, ‖v.value t x‖ ≤ C) (t : I)
    (μ : ProbabilityMeasure (F.Slice t)) (s : ↥(I ∩ Iio (t : ℝ))) :
    (∫ x, (v.fromIntrinsicSupportOfBounded hI C hb).value t x ∂μ.toMeasure) =
      ∫ y, v.value ⟨s, s.property.1⟩ y
        ∂((F.supportConjugateHeatFlowOfTerminal t μ).probability s).toMeasure := by
  rw [← v.boundedAmbientExtension_eq_fromIntrinsicSupportOfBounded hI C hb]
  exact v.boundedAmbientExtension_integral_terminal C hb t μ s

end Bamler.MetricFlow
