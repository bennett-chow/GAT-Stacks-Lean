/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Algebra.Order.Chebyshev

/-! Finite sums preserve actual mean-square convergence on varying compact sources. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory

/-- A finite sum of continuous errors tending to zero in mean square also
tends to zero in mean square, on the same varying compact measured spaces. -/
theorem tendsto_integral_sq_finite_sum_zero
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μs : ∀ i, ProbabilityMeasure (X i))
    {ι : Type*} [Fintype ι] (f : ι → ∀ i, C(X i, ℝ))
    (hf : ∀ α, Tendsto (fun i => ∫ x, (f α i x) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, (∑ α, f α i x) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0) := by
  classical
  have hi (i : ℕ) (α : ι) : Integrable (fun x => (f α i x) ^ 2)
      (μs i : Measure (X i)) :=
    ((f α i).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb (i : ℕ) : (∫ x, (∑ α, f α i x) ^ 2 ∂(μs i : Measure (X i))) ≤
      (Fintype.card ι : ℝ) * ∑ α, ∫ x, (f α i x) ^ 2 ∂(μs i : Measure (X i)) := by
    rw [← integral_finsetSum _ fun α _ => hi i α, ← integral_const_mul]
    apply integral_mono
    · exact ((continuous_finsetSum Finset.univ fun α _ => (f α i).continuous).pow 2)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (integrable_finsetSum _ fun α _ => hi i α).const_mul _
    · intro x
      simpa only [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun α => f α i x))
  apply squeeze_zero (fun i => integral_nonneg (fun x => sq_nonneg _)) hb
  have ht := (tendsto_finsetSum Finset.univ fun α _ => hf α).const_mul (Fintype.card ι : ℝ)
  simpa only [Finset.sum_const_zero, mul_zero] using ht
end MeasureTheory
