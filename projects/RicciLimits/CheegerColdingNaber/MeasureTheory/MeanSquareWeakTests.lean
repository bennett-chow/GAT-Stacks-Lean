/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ContinuousL2Tests
import CheegerColdingNaber.Analysis.InnerProductSpace.VaryingPairing

/-! Mean-square continuous test errors preserve weak scalar limits in varying L2 spaces. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MeasureTheory

/-- A continuous source test converging in actual mean square to a transported
continuous field can test any eventually bounded weak scalar L2 sequence.
No strong convergence of the tested L2 functions is required. -/
theorem tendsto_integral_mul_of_mean_square_and_scalar_tests
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μs : ∀ i, ProbabilityMeasure (X i))
    {Z : Type*} [TopologicalSpace Z]
    (e : ∀ i, C(X i, Z)) (a : ∀ i, C(X i, ℝ)) (A : C(Z, ℝ))
    (ha : Tendsto (fun i => ∫ x, (a i x - A (e i x)) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0))
    (b : ∀ i, Lp ℝ 2 (μs i : Measure (X i)))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (j : Y → Z) (f : Lp ℝ 2 μ)
    {B : ℝ} (hb : ∀ᶠ i in atTop, ‖b i‖ ≤ B)
    (htests : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ y, f y * T (j y) ∂μ))) :
    Tendsto (fun i => ∫ x, b i x * a i x ∂(μs i : Measure (X i)))
      atTop (𝓝 (∫ y, f y * A (j y) ∂μ)) := by
  let aL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (a i)
  let AL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (A.comp (e i))
  have hsq (i : ℕ) : ‖aL i - AL i‖ ^ 2 =
      ∫ x, (a i x - A (e i x)) ^ 2 ∂(μs i : Measure (X i)) := by
    dsimp only [aL, AL]
    rw [← map_sub, norm_sq_continuous_toLp_eq_integral]
    rfl
  have hnorm : Tendsto (fun i => ‖aL i - AL i‖) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => ‖aL i - AL i‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hsq] using ha
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt
  have hfix : Tendsto (fun i => inner ℝ (b i) (AL i)) atTop
      (𝓝 (∫ y, f y * A (j y) ∂μ)) := by
    simpa only [AL, inner_continuous_toLp_eq_integral, ContinuousMap.comp_apply] using htests A
  simpa only [aL, inner_continuous_toLp_eq_integral] using
    tendsto_inner_of_norm_sub_zero b aL AL hb hnorm hfix
end MeasureTheory
