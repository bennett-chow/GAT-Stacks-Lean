/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.InnerProductSpace.DominatedLinearImage
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Weak L2 compactness on compact realizations with varying source probabilities. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Bounded canonical L2 functions on varying compact probability spaces have
one subsequence and an actual L2 limit tested by every continuous ambient function. -/
theorem exists_weak_l2_subsequence_of_probability_map
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, Lp ℝ 2 (μ i : Measure (X i))) {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (w : Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧ ‖w‖ ≤ C ∧
      ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, f (σ i) x * T (e (σ i) x)
        ∂(μ (σ i) : Measure (X (σ i)))) atTop
        (𝓝 (∫ z, w z * T z ∂(ν : Measure Z))) := by
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hf 0)
  let P (i : ℕ) : C(Z, ℝ) →L[ℝ] Lp ℝ 2 (μ i : Measure (X i)) :=
    (ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ).comp
      (ContinuousMap.compCLM ℝ ℝ (e i))
  let L (i : ℕ) : StrongDual ℝ C(Z, ℝ) := (innerSL ℝ (f i)).comp (P i)
  have hP (i : ℕ) (T : C(Z, ℝ)) : ‖P i T‖ ≤ ‖T‖ := by
    have hn : ‖(ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ :
        C(X i, ℝ) →L[ℝ] Lp ℝ 2 (μ i : Measure (X i)))‖ ≤ 1 := by
      simpa only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one,
        NNReal.coe_one, Real.one_rpow] using ContinuousMap.toLp_norm_le (p := 2)
          (𝕜 := ℝ) (E := ℝ) (μ i : Measure (X i))
    calc
      _ ≤ ‖(ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ :
          C(X i, ℝ) →L[ℝ] Lp ℝ 2 (μ i : Measure (X i)))‖ * ‖T.comp (e i)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖T.comp (e i)‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ ≤ ‖T‖ := by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg T)).mpr
          (fun x => T.norm_coe_le_norm (e i x))
  have hL (i : ℕ) : ‖L i‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro T
    exact (norm_inner_le_norm (f i) (P i T)).trans
      (mul_le_mul (hf i) (hP i T) (norm_nonneg _) hC)
  obtain ⟨l, _, σ, hσ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ C(Z, ℝ) (0 : StrongDual ℝ C(Z, ℝ)) C)
      (fun i => show StrongDual.toWeakDual (L i) ∈
        WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 C by
        change (L i : StrongDual ℝ C(Z, ℝ)) ∈
          Metric.closedBall (0 : StrongDual ℝ C(Z, ℝ)) C
        exact (mem_closedBall_zero_iff (E := StrongDual ℝ C(Z, ℝ))).mpr (hL i))
  have hweak (T : C(Z, ℝ)) : Tendsto (fun i => L (σ i) T) atTop (𝓝 (l T)) :=
    (WeakDual.eval_continuous T).tendsto l |>.comp hlim
  have hbound (T : C(Z, ℝ)) : |l T| ≤
      C * ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖ := by
    apply le_of_tendsto_of_tendsto (hweak T).abs
      (tendsto_const_nhds.mul
        ((tendsto_norm_continuous_toLp_comp_of_probability_map μ e hμ T).comp
          hσ.tendsto_atTop))
    exact Eventually.of_forall fun i => (abs_real_inner_le_norm (f (σ i)) (P (σ i) T)).trans
      (mul_le_mul_of_nonneg_right (hf (σ i)) (norm_nonneg _))
  obtain ⟨w, hw, hwT⟩ := InnerProductSpace.exists_inner_representative_of_linear_image_bound
    (ContinuousMap.toLp 2 (ν : Measure Z) ℝ).toLinearMap l.toStrongDual.toLinearMap hC hbound
  refine ⟨σ, w, hσ, hw, ?_⟩
  intro T
  have heq (i : ℕ) : L i T = ∫ x, f i x * T (e i x) ∂(μ i : Measure (X i)) := by
    change inner ℝ (f i) (ContinuousMap.toLp 2 _ ℝ (T.comp (e i))) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ i : Measure (X i))
      (𝕜 := ℝ) (T.comp (e i))] with x hx
    simp only [hx, ContinuousMap.comp_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
  have heqw : l T = ∫ z, w z * T z ∂(ν : Measure Z) := by
    change l.toStrongDual.toLinearMap T = _
    rw [← hwT T]
    change inner ℝ w (ContinuousMap.toLp 2 (ν : Measure Z) ℝ T) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (ν : Measure Z)
      (𝕜 := ℝ) T] with z hz
    simp only [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  simpa only [heq, heqw] using hweak T
end MeasureTheory
