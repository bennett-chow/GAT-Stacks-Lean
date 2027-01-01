/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.InterpolatedCover
import RicciFlow.Analysis.Elliptic.ShortRecovery
import RicciFlow.Analysis.Elliptic.MomentModel

/-! # Short solutions from regular strictly positive inputs

The old correction is allowed to be semipositive. In the product
application it includes the flat contribution left over after subtraction.
The test scale represents the final correction with the same subtraction.
-/

open Set Filter Real
open scoped ContDiff Topology

namespace MeasureTheory

variable {Y X I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  {D : I → LeviMean Y} {P : Set (X → ℝ)}

/-- The extension need not attain its largest absolute value on the
regular set. A bound on the compactification suffices. -/
theorem boundedClass_of_meanClass [CompactSpace Y] {ι : X → Y} (h : IsMeanClass D ι P) :
    IsBoundedClass P := by
  intro u hu
  obtain ⟨f, cf, rfl, _⟩ := (h u).mp hu
  obtain ⟨B, bound⟩ := isCompact_univ.bddAbove_image cf.abs.continuousOn
  exact ⟨max 0 B, le_max_left _ _, fun x =>
    (bound ⟨ι x, mem_univ _, rfl⟩).trans (le_max_right _ _)⟩

namespace RegularMassChart

variable [TopologicalSpace X] [MeasurableSpace X]
  {m : (X → ℝ) → Measure X} {μ : Measure X} {n : ℕ}
  {C : RegularMassChart X Y n} {h : ℝ} {v : X → ℝ}
  {R : ℝ → (X → ℝ) → (X → ℝ) → Prop}

/-- Weak tests for a continuous input, interpreted only in neighborhoods
of regular points. -/
def HasWeakInput (C : RegularMassChart X Y n) (D : I → LeviMean Y) (v : X → ℝ) : Prop :=
  ∃ f : Y → ℝ, Continuous f ∧ v = f ∘ C.inclusion ∧
    ∀ y ∈ range C.inclusion, HasMeanBoundAt D 0 y f

/-- The geometric existence problem concerns only regular smooth, strict
inputs in the intermediate classes. R is evaluated at the shortened time. -/
def SolvesStrictInputs (C : RegularMassChart X Y n) (D : I → LeviMean Y)
    (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) (μ : Measure X) (h : ℝ)
    (R : ℝ → (X → ℝ) → (X → ℝ) → Prop) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ f : Y → ℝ, Continuous f →
    (∀ y ∈ range C.inclusion, HasStrictMeans (fun i => (D i).interpolate t) y f) →
    (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) →
    ∃ u, SolvesExponentialStep P m μ ((1 - t) * h) (f ∘ C.inclusion) u ∧
      R ((1 - t) * h) (f ∘ C.inclusion) u

/-- Obtain arbitrarily accurate short inputs on the same patch cover.
The strictness used to start smoothing is t, which may tend to zero. -/
theorem SolvesStrictInputs.short [T2Space Y] [OpensMeasurableSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (solver : C.SolvesStrictInputs D P m μ h R) (incl : Continuous C.inclusion)
    (centers : ∀ x, Tendsto (C.inclusion ∘ C.chart x) (𝓝 0) (𝓝 (C.inclusion x)))
    (patches : HasMomentCover E D C.inclusion (fun x => C.inclusion ∘ C.chart x)
      (range C.inclusion))
    (input : C.HasWeakInput D v) : HasShortSolutions P m μ h v R := by
  intro t ht half
  obtain ⟨f, cf, rfl, weak⟩ := input
  obtain ⟨_, _, _, cover⟩ := (patches.interpolate t).richberg
  obtain ⟨b, cb, _, close, smooth⟩ := cover.approximate (isMaxStableGerm_strictMeans _)
    (isMaxStableGerm_smoothInCharts centers) (continuous_const.mul cf)
    (fun y hy => LeviMean.strict_of_weak (weak y hy) ht (by linarith)) ht
  obtain ⟨u, sol, geo⟩ := solver t ht half b cb (fun y hy => (smooth y hy).1)
    (fun x => (smooth _ ⟨x, rfl⟩).2 x rfl)
  refine ⟨_, u, cb.comp incl, ?_, sol, geo⟩
  intro x
  obtain ⟨lo, hi⟩ := close (C.inclusion x)
  simp only [Function.comp_apply, Pi.mul_apply] at lo hi ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RegularMassChart

end MeasureTheory
