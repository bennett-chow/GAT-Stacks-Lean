/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ContinuousL2Tests

/-! Sharp lower semicontinuity of L2 norms tested in a compact ambient realization. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Actual scalar-test convergence and an eventual sharp source norm bound give
that same bound on the canonical limit L2 element. -/
theorem norm_le_of_varying_l2_scalar_tests
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, Lp ℝ 2 (μ i : Measure (X i))) (w : Lp ℝ 2 (ν : Measure Z))
    (hweak : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, f i x * T (e i x)
      ∂(μ i : Measure (X i))) atTop (𝓝 (∫ z, w z * T z ∂(ν : Measure Z))))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖f i‖ ≤ C + ε) : ‖w‖ ≤ C := by
  apply Lp.norm_le_of_continuous_inner_bound (ν : Measure Z) w hC
  intro T
  have hε (ε : ℝ) (hε : 0 < ε) : |∫ z, w z * T z ∂(ν : Measure Z)| ≤
      (C + ε) * ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖ := by
    apply le_of_tendsto_of_tendsto (hweak T).abs
      (tendsto_const_nhds.mul (tendsto_norm_continuous_toLp_comp_of_probability_map μ e hμ T))
    filter_upwards [hbound ε hε] with i hi
    have heq : (∫ x, f i x * T (e i x) ∂(μ i : Measure (X i))) =
        inner ℝ (f i) (ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ (T.comp (e i))) :=
      (inner_continuous_toLp_eq_integral _ (f i) (T.comp (e i))).symm
    rw [heq]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  have ht : Tendsto
      (fun ε : ℝ => (C + ε) * ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖)
      (𝓝[>] 0) (𝓝 (C * ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖)) := by
    have hc : Continuous (fun ε : ℝ =>
        (C + ε) * ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hpos
  exact hε ε hpos
end MeasureTheory
