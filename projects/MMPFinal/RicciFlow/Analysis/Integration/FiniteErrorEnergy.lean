/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CoefficientBudget

/-!
# Finite calibration errors on probability sources

The summed L1 error is controlled by the total squared error. The
estimate also applies to varying source spaces and arbitrary filters.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace MeasureTheory
/-- The sum of L1 errors is bounded by the square root of their total L2 energy. -/
theorem sum_integral_abs_le_sqrt_card_mul_sqrt_energy
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset I) (e : I → Ω → ℝ) (he : ∀ j ∈ s, MemLp (e j) 2 μ) :
    (∑ j ∈ s, ∫ x, |e j x| ∂μ) ≤
      Real.sqrt (s.card : ℝ) * Real.sqrt (∑ j ∈ s, ∫ x, (e j x) ^ 2 ∂μ) := by
  have h1 := Finset.sum_le_sum fun j hj => integral_abs_le_sqrt_integral_sq (he j hj)
  have h2 := Real.sum_sqrt_mul_sqrt_le s
    (f := fun _ : I => (1 : ℝ)) (g := fun j => ∫ x, (e j x) ^ 2 ∂μ)
    (fun _ => by norm_num) (fun j => integral_nonneg fun x => sq_nonneg (e j x))
  apply h1.trans
  simpa using h2

/-- Vanishing total squared error gives vanishing summed L1 error on varying probability sources. -/
theorem tendsto_sum_integral_abs_of_total_energy_tendsto_zero
    {J I : Type*} {l : Filter J} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset I) (e : (i : J) → I → Ω i → ℝ)
    (he : ∀ i j, j ∈ s → MemLp (e i j) 2 (μ i))
    (hE : Tendsto (fun i => ∑ j ∈ s, ∫ x, (e i j x) ^ 2 ∂μ i) l (𝓝 0)) :
    Tendsto (fun i => ∑ j ∈ s, ∫ x, |e i j x| ∂μ i) l (𝓝 0) := by
  apply squeeze_zero
    (fun i => Finset.sum_nonneg fun j _ => integral_nonneg fun x => abs_nonneg (e i j x))
    (fun i => sum_integral_abs_le_sqrt_card_mul_sqrt_energy s (e i) (he i))
  simpa only [Real.sqrt_zero, mul_zero] using hE.sqrt.const_mul (Real.sqrt (s.card : ℝ))
end MeasureTheory
