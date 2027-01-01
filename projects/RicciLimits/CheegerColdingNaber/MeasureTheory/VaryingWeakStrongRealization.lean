/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingWeakToStrongL2
import CheegerColdingNaber.MeasureTheory.L2SquareIntegral

/-! Weak scalar tests and a sharp norm upper bound give genuine varying mean-square convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Weak scalar tests with the sharp limiting norm bound construct continuous
ambient approximants and genuine double mean-square convergence along every index. -/
theorem exists_mean_square_realization_of_weak_tests_and_sharp_norm
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (u : ∀ i, Lp ℝ 2 (μs i : Measure (X i))) (f : Lp ℝ 2 (ν : Measure Z))
    (hweak : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, u i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, f z * T z ∂(ν : Measure Z))))
    (hnorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖u i‖ ^ 2 ≤ ‖f‖ ^ 2 + ε) :
    ∃ F : ℕ → C(Z, ℝ),
      Tendsto (fun m => ContinuousMap.toLp 2 (ν : Measure Z) ℝ (F m)) atTop (𝓝 f) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
        (∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤
          ENNReal.ofReal ε := by
  have hd := ContinuousMap.toLp_denseRange ℝ (ν : Measure Z) ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  choose F hF using fun m : ℕ => hd.exists_dist_lt f
    (show 0 < (1 : ℝ) / ((m : ℝ) + 1) by positivity)
  have hdist : Tendsto (fun m => dist (ContinuousMap.toLp 2 (ν : Measure Z) ℝ (F m)) f)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun m => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro m
    simpa only [dist_comm] using (hF m).le
  have hconv := tendsto_iff_dist_tendsto_zero.mpr hdist
  exact ⟨F, hconv,
    mean_square_realization_of_weak_tests_and_sharp_norm μs e hμ u f hweak hnorm F hconv⟩
end MeasureTheory
