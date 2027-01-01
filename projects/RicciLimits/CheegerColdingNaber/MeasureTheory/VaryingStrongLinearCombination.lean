/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingStrongNorm

/-! Strong realization is stable under real linear combinations on the same source maps. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Two scalar-weak sequences with sharp limiting norms admit every real
linear combination, with exact norm convergence, all ambient scalar tests,
and constructed double mean-square realization on the original maps. -/
theorem varying_strong_linear_combination
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (u v : ∀ i, Lp ℝ 2 (μs i : Measure (X i))) (f g : Lp ℝ 2 (ν : Measure Z))
    (hu : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, u i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, f z * T z ∂(ν : Measure Z))))
    (hunorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖u i‖ ^ 2 ≤ ‖f‖ ^ 2 + ε)
    (hv : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, v i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, g z * T z ∂(ν : Measure Z))))
    (hvnorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖v i‖ ^ 2 ≤ ‖g‖ ^ 2 + ε)
    (a b : ℝ) :
    Tendsto (fun i => ‖a • u i + b • v i‖ ^ 2) atTop (𝓝 (‖a • f + b • g‖ ^ 2)) ∧
    (∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, (a • u i + b • v i) x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, (a • f + b • g) z * T z ∂(ν : Measure Z)))) ∧
    ∃ F : ℕ → C(Z, ℝ),
      Tendsto (fun m => ContinuousMap.toLp 2 (ν : Measure Z) ℝ (F m)) atTop
        (𝓝 (a • f + b • g)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
        (∫⁻ x, ‖(a • u i + b • v i) x - F m (e i x)‖ₑ ^ 2
          ∂(μs i : Measure (X i))) ≤ ENNReal.ofReal ε := by
  have huN := tendsto_norm_sq_of_varying_weak_tests_and_sharp_norm μs e hμ u f hu hunorm
  have hvN := tendsto_norm_sq_of_varying_weak_tests_and_sharp_norm μs e hμ v g hv hvnorm
  have hb : ∃ B : ℝ, ∀ᶠ i in atTop, ‖v i‖ ≤ B := by
    refine ⟨‖g‖ + 1, ?_⟩
    filter_upwards [hvnorm 1 (by norm_num)] with i hi
    nlinarith [norm_nonneg (v i), norm_nonneg g]
  have hpair := tendsto_inner_of_varying_strong_weak_tests μs e hμ u v f g hu hunorm hv hb
  have hnorm : Tendsto (fun i => ‖a • u i + b • v i‖ ^ 2) atTop
      (𝓝 (‖a • f + b • g‖ ^ 2)) := by
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    exact ((huN.const_mul (a ^ 2)).add
      (((hpair.const_mul a).const_mul b).const_mul 2)).add (hvN.const_mul (b ^ 2))
  have hweak : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x,
      (a • u i + b • v i) x * T (e i x) ∂(μs i : Measure (X i))) atTop
      (𝓝 (∫ z, (a • f + b • g) z * T z ∂(ν : Measure Z))) := by
    intro T
    have huT : Tendsto (fun i => inner ℝ (u i)
        (ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (T.comp (e i)))) atTop
        (𝓝 (inner ℝ f (ContinuousMap.toLp 2 (ν : Measure Z) ℝ T))) := by
      simpa only [inner_continuous_toLp_eq_integral, ContinuousMap.comp_apply] using hu T
    have hvT : Tendsto (fun i => inner ℝ (v i)
        (ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (T.comp (e i)))) atTop
        (𝓝 (inner ℝ g (ContinuousMap.toLp 2 (ν : Measure Z) ℝ T))) := by
      simpa only [inner_continuous_toLp_eq_integral, ContinuousMap.comp_apply] using hv T
    have hh : Tendsto (fun i => inner ℝ (a • u i + b • v i)
        (ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (T.comp (e i)))) atTop
        (𝓝 (inner ℝ (a • f + b • g) (ContinuousMap.toLp 2 (ν : Measure Z) ℝ T))) := by
      simpa only [inner_add_left, real_inner_smul_left] using
        (huT.const_mul a).add (hvT.const_mul b)
    simpa only [inner_continuous_toLp_eq_integral, ContinuousMap.comp_apply] using hh
  refine ⟨hnorm, hweak, ?_⟩
  apply exists_mean_square_realization_of_weak_tests_and_sharp_norm μs e hμ
    (fun i => a • u i + b • v i) (a • f + b • g) hweak
  intro ε hε
  exact (hnorm.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).mono fun _ hi => hi.le
end MeasureTheory
