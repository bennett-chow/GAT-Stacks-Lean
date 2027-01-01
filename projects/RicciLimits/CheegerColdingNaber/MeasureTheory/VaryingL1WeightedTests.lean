/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Uniformly bounded continuous weights preserve actual varying L1 differences. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MeasureTheory

/-- Vanishing actual L1 difference on varying compact measured spaces implies
vanishing difference of every uniformly bounded continuous weighted integral. -/
theorem tendsto_weighted_integral_sub_of_continuous_L1_difference
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (u v T : ∀ i, C(X i, ℝ)) {C : ℝ} (hT : ∀ i x, ‖T i x‖ ≤ C)
    (hL1 : Tendsto (fun i => ∫ x, |u i x - v i x| ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => (∫ x, T i x * u i x ∂μ i) - ∫ x, T i x * v i x ∂μ i)
      atTop (𝓝 0) := by
  have hint (i : ℕ) (a : C(X i, ℝ)) : Integrable a (μ i) :=
    a.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : Tendsto (fun i => ∫ x, T i x * (u i x - v i x) ∂μ i) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro i
      have hh := norm_integral_le_of_norm_le
        ((hint i (u i - v i)).abs.const_mul C)
        (Eventually.of_forall fun x =>
          show ‖T i x * (u i x - v i x)‖ ≤ C * |u i x - v i x| from by
            rw [norm_mul, Real.norm_eq_abs (u i x - v i x)]
            exact mul_le_mul_of_nonneg_right (hT i x) (abs_nonneg _))
      simpa only [integral_const_mul, ContinuousMap.sub_apply] using hh
    · simpa only [mul_zero] using hL1.const_mul C
  have heq (i : ℕ) : (∫ x, T i x * (u i x - v i x) ∂μ i) =
      (∫ x, T i x * u i x ∂μ i) - ∫ x, T i x * v i x ∂μ i := by
    simp_rw [mul_sub]
    exact integral_sub (hint i (T i * u i)) (hint i (T i * v i))
  simpa only [heq] using hd
end MeasureTheory
