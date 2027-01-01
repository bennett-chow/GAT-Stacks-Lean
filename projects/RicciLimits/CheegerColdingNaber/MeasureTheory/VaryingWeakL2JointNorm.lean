/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2Norm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Scalar weak tests preserve sharp joint finite-family L2 energy bounds. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Coordinatewise scalar weak convergence preserves the sharp sum of squared
L2 norms. The source bound is joint, so the result has no dimension factor. -/
theorem sum_norm_sq_le_of_varying_l2_family_tests
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    {ι : Type*} [Fintype ι]
    (f : ∀ i, ι → Lp ℝ 2 (μ i : Measure (X i)))
    (w : ι → Lp ℝ 2 (ν : Measure Z))
    (hweak : ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, f i α x * T (e i x)
      ∂(μ i : Measure (X i))) atTop (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))))
    {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∑ α, ‖f i α‖ ^ 2 ≤ A + ε) :
    ∑ α, ‖w α‖ ^ 2 ≤ A := by
  classical
  let W : PiLp 2 (fun _ : ι => Lp ℝ 2 (ν : Measure Z)) := WithLp.toLp 2 w
  let F (i : ℕ) : PiLp 2 (fun _ : ι => Lp ℝ 2 (μ i : Measure (X i))) :=
    WithLp.toLp 2 (f i)
  let P (T : ι → C(Z, ℝ)) : PiLp 2 (fun _ : ι => Lp ℝ 2 (ν : Measure Z)) :=
    WithLp.toLp 2 (fun α => ContinuousMap.toLp 2 (ν : Measure Z) ℝ (T α))
  let Q (i : ℕ) (T : ι → C(Z, ℝ)) :
      PiLp 2 (fun _ : ι => Lp ℝ 2 (μ i : Measure (X i))) :=
    WithLp.toLp 2 (fun α => ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ
      ((T α).comp (e i)))
  have hd : DenseRange P :=
    (PiLp.homeomorph 2 (fun _ : ι => Lp ℝ 2 (ν : Measure Z))).symm.surjective.denseRange.comp
      (DenseRange.piMap fun _ : ι => ContinuousMap.toLp_denseRange ℝ (ν : Measure Z) ℝ
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
      (PiLp.homeomorph 2 (fun _ : ι => Lp ℝ 2 (ν : Measure Z))).symm.continuous
  have hF (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ‖F i‖ ≤ Real.sqrt A + ε := by
    have hgap : 0 < (Real.sqrt A + ε) ^ 2 - A := by
      nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg A]
    filter_upwards [hbound _ hgap] with i hi
    have heq : ‖F i‖ ^ 2 = ∑ α, ‖f i α‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
    nlinarith [Real.sqrt_nonneg A, norm_nonneg (F i)]
  have hQ (T : ι → C(Z, ℝ)) : Tendsto (fun i => ‖Q i T‖) atTop (𝓝 ‖P T‖) := by
    simp only [Q, P, PiLp.norm_eq_of_L2]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_finsetSum _ fun α _ =>
        (tendsto_norm_continuous_toLp_comp_of_probability_map μ e hμ (T α)).pow 2)
  have hpair (T : ι → C(Z, ℝ)) :
      Tendsto (fun i => inner ℝ (F i) (Q i T)) atTop (𝓝 (inner ℝ W (P T))) := by
    simp only [F, Q, W, P, PiLp.inner_apply,
      inner_continuous_toLp_eq_integral, ContinuousMap.comp_apply]
    exact tendsto_finsetSum _ fun α _ => hweak α (T α)
  have htest (T : ι → C(Z, ℝ)) : |inner ℝ W (P T)| ≤ Real.sqrt A * ‖P T‖ := by
    have hε (ε : ℝ) (hε : 0 < ε) :
        |inner ℝ W (P T)| ≤ (Real.sqrt A + ε) * ‖P T‖ := by
      apply le_of_tendsto_of_tendsto (hpair T).abs (tendsto_const_nhds.mul (hQ T))
      filter_upwards [hF ε hε] with i hi
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    have ht : Tendsto (fun ε : ℝ => (Real.sqrt A + ε) * ‖P T‖)
        (𝓝[>] 0) (𝓝 (Real.sqrt A * ‖P T‖)) := by
      have hc : Continuous (fun ε : ℝ => (Real.sqrt A + ε) * ‖P T‖) := by fun_prop
      simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact hε ε hpos
  have hall (V : PiLp 2 (fun _ : ι => Lp ℝ 2 (ν : Measure Z))) :
      |inner ℝ W V| ≤ Real.sqrt A * ‖V‖ := by
    refine hd.induction_on V ?_ htest
    exact isClosed_le (continuous_const.inner continuous_id).abs
      (continuous_const.mul continuous_norm)
  have hh := hall W
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hh
  have hn : ‖W‖ ≤ Real.sqrt A := by nlinarith [norm_nonneg W, Real.sqrt_nonneg A]
  have hs := pow_le_pow_left₀ (norm_nonneg W) hn 2
  simpa only [PiLp.norm_sq_eq_of_L2, W, PiLp.toLp_apply, Real.sq_sqrt hA] using hs
end MeasureTheory
