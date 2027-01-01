/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Normalization and composition of density kernels

These lemmas use Mathlib's canonical `Kernel.withDensity` construction. Joint
measurability is explicit: without it that construction returns the zero kernel.
The normalization equivalence and the density-composition formula support the
measure-valued interface for conjugate heat kernels in the Bamler blueprint.
They neither construct an evolving heat kernel nor prove a geometric estimate.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {κ : Kernel α β} {η : Kernel β γ}

/-- A jointly measurable density gives a Markov kernel exactly when every row
has total mass one. The underlying kernel need only be s-finite. -/
theorem isMarkovKernel_withDensity_iff [IsSFiniteKernel κ] {f : α → β → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    IsMarkovKernel (κ.withDensity f) ↔ ∀ a, ∫⁻ b, f a b ∂κ a = 1 := by
  constructor
  · intro h a
    let := h
    have hm := measure_univ (μ := (κ.withDensity f) a)
    rwa [Kernel.withDensity_apply' κ hf a Set.univ, Measure.restrict_univ] at hm
  · intro hmass
    constructor
    intro a
    constructor
    rw [Kernel.withDensity_apply' κ hf a Set.univ, Measure.restrict_univ]
    exact hmass a

/-- Composition of kernels given by jointly measurable densities, evaluated on
a measurable set. No probability or finite-integral assumption is needed. -/
theorem withDensity_comp_apply [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {f : α → β → ℝ≥0∞} {g : β → γ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (a : α) {s : Set γ} (hs : MeasurableSet s) :
    ((η.withDensity g) ∘ₖ (κ.withDensity f)) a s =
      ∫⁻ b, f a b * ∫⁻ c in s, g b c ∂η b ∂κ a := by
  rw [Kernel.comp_apply' _ _ a hs]
  rw [Kernel.lintegral_withDensity κ hf a ((η.withDensity g).measurable_coe hs)]
  simp_rw [Kernel.withDensity_apply' η hg]

end ProbabilityTheory.Kernel
