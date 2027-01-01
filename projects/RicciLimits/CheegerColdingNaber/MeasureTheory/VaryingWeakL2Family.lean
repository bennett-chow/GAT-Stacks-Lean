/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.InnerProductSpace.DominatedLinearImage
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport
import CheegerColdingNaber.Analysis.NormedSpace.WeakDualFamily
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! One weak L2 subsequence for countably many actual source functions. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- A countable family of bounded canonical L2 functions on varying compact
probability spaces has one subsequence and actual L2 limits for all coordinates. -/
theorem exists_weak_l2_family_subsequence_of_probability_map
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν))
    {ι : Type*} [Countable ι]
    (f : ∀ i, ι → Lp ℝ 2 (μ i : Measure (X i))) {C : ι → ℝ}
    (hf : ∀ i α, ‖f i α‖ ≤ C α) :
    ∃ (σ : ℕ → ℕ) (w : ι → Lp ℝ 2 (ν : Measure Z)), StrictMono σ ∧
      (∀ α, ‖w α‖ ≤ C α) ∧
      ∀ α, ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, f (σ i) α x * T (e (σ i) x)
        ∂(μ (σ i) : Measure (X (σ i)))) atTop
        (𝓝 (∫ z, w α z * T z ∂(ν : Measure Z))) := by
  classical
  have hC (α : ι) : 0 ≤ C α := (norm_nonneg (f 0 α)).trans (hf 0 α)
  let P (i : ℕ) : C(Z, ℝ) →L[ℝ] Lp ℝ 2 (μ i : Measure (X i)) :=
    (ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ).comp
      (ContinuousMap.compCLM ℝ ℝ (e i))
  let L (i : ℕ) (α : ι) : StrongDual ℝ C(Z, ℝ) := (innerSL ℝ (f i α)).comp (P i)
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
  have hL (i : ℕ) (α : ι) : ‖L i α‖ ≤ C α := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hC α)
    intro T
    exact (norm_inner_le_norm (f i α) (P i T)).trans
      (mul_le_mul (hf i α) (hP i T) (norm_nonneg _) (hC α))
  obtain ⟨σ, l, hσ, _, hweak⟩ := WeakDual.exists_countable_family_subsequence L hL
  have hbound (α : ι) (T : C(Z, ℝ)) : |l α T| ≤
      C α * ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖ := by
    apply le_of_tendsto_of_tendsto (hweak α T).abs
      (tendsto_const_nhds.mul
        ((tendsto_norm_continuous_toLp_comp_of_probability_map μ e hμ T).comp
          hσ.tendsto_atTop))
    exact Eventually.of_forall fun i => (abs_real_inner_le_norm (f (σ i) α) (P (σ i) T)).trans
      (mul_le_mul_of_nonneg_right (hf (σ i) α) (norm_nonneg _))
  have hex (α : ι) : ∃ w : Lp ℝ 2 (ν : Measure Z), ‖w‖ ≤ C α ∧
      ∀ T, inner ℝ w (ContinuousMap.toLp 2 (ν : Measure Z) ℝ T) = l α T :=
    InnerProductSpace.exists_inner_representative_of_linear_image_bound
      (ContinuousMap.toLp 2 (ν : Measure Z) ℝ).toLinearMap (l α).toLinearMap
      (hC α) (hbound α)
  choose w hw hwT using hex
  refine ⟨σ, w, hσ, hw, ?_⟩
  intro α T
  have heq (i : ℕ) : L i α T = ∫ x, f i α x * T (e i x) ∂(μ i : Measure (X i)) := by
    change inner ℝ (f i α) (ContinuousMap.toLp 2 _ ℝ (T.comp (e i))) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ i : Measure (X i))
      (𝕜 := ℝ) (T.comp (e i))] with x hx
    simp only [hx, ContinuousMap.comp_apply, RCLike.inner_apply,
      conj_trivial, mul_comm]
  have heqw : l α T = ∫ z, w α z * T z ∂(ν : Measure Z) := by
    rw [← hwT α T]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (ν : Measure Z)
      (𝕜 := ℝ) T] with z hz
    simp only [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  simpa only [heq, heqw] using hweak α T
end MeasureTheory
