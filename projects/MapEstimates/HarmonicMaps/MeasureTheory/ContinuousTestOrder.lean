/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Ordering finite measures by continuous tests

Nonnegative bounded continuous tests determine the order of regular finite
measures. Open sets follow by inner approximation, and arbitrary sets by outer
regularity. This retains possible singular parts of the measures.
-/
open MeasureTheory Set
open scoped BoundedContinuousFunction
noncomputable section
namespace MeasureTheory.Measure
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [NormalSpace X]

/-- Nonnegative bounded continuous test inequalities imply domination of measures. -/
theorem le_of_integral_boundedContinuousFunction_le
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [InnerRegularCompactLTTop μ] [InnerRegularCompactLTTop ν] [OuterRegular ν]
    (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) : μ ≤ ν := by
  have hopen (U : Set X) (hU : IsOpen U) : μ U ≤ ν U := by
    rw [hU.measure_eq_biSup_integral_continuous μ,
      hU.measure_eq_biSup_integral_continuous ν]
    apply iSup_mono
    intro f
    apply iSup_mono
    intro hf
    apply iSup_mono
    intro hfU
    apply iSup_mono
    intro hf₀
    apply iSup_mono
    intro hf₁
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 2 (by
      intro x y
      rw [Real.dist_eq]
      change |f x - f y| ≤ 2
      have hx₀ : 0 ≤ f x := hf₀ x
      have hy₀ : 0 ≤ f y := hf₀ y
      have hx₁ : f x ≤ 1 := hf₁ x
      have hy₁ : f y ≤ 1 := hf₁ y
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    exact ENNReal.ofReal_le_ofReal (h g hf₀)
  intro S
  rw [S.measure_eq_iInf_isOpen ν]
  simp only [le_iInf_iff]
  intro U hSU hU
  exact (measure_mono hSU).trans (hopen U hU)
end MeasureTheory.Measure
