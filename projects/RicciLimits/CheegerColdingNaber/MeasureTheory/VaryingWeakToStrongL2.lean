/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ContinuousL2Tests
import CheegerColdingNaber.MeasureTheory.L2SquareIntegral

/-! Weak scalar tests and a sharp norm upper bound give genuine varying mean-square convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Weak scalar testing and a sharp eventual squared-norm bound recover the
same continuous approximants in double mean square on every original source index. -/
theorem mean_square_realization_of_weak_tests_and_sharp_norm
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (u : ∀ i, Lp ℝ 2 (μs i : Measure (X i))) (f : Lp ℝ 2 (ν : Measure Z))
    (hweak : ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, u i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, f z * T z ∂(ν : Measure Z))))
    (hnorm : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ‖u i‖ ^ 2 ≤ ‖f‖ ^ 2 + ε)
    (F : ℕ → C(Z, ℝ))
    (hF : Tendsto (fun m => ContinuousMap.toLp 2 (ν : Measure Z) ℝ (F m)) atTop (𝓝 f)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤
        ENNReal.ofReal ε := by
  let P (m : ℕ) := ContinuousMap.toLp 2 (ν : Measure Z) ℝ (F m)
  let Q (m i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ ((F m).comp (e i))
  have hQ (m : ℕ) : Tendsto (fun i => ‖Q m i‖ ^ 2) atTop (𝓝 (‖P m‖ ^ 2)) :=
    (tendsto_norm_continuous_toLp_comp_of_probability_map μs e hμ (F m)).pow 2
  have hpair (m : ℕ) : Tendsto (fun i => inner ℝ (u i) (Q m i)) atTop
      (𝓝 (inner ℝ f (P m))) := by
    simpa only [Q, P, inner_continuous_toLp_eq_integral, ContinuousMap.comp_apply] using hweak (F m)
  have hrest (m : ℕ) : Tendsto
      (fun i => ‖f‖ ^ 2 - 2 * inner ℝ (u i) (Q m i) + ‖Q m i‖ ^ 2)
      atTop (𝓝 (‖f - P m‖ ^ 2)) := by
    rw [norm_sub_sq_real]
    exact (tendsto_const_nhds.sub ((hpair m).const_mul 2)).add (hQ m)
  have hbound (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ‖u i - Q m i‖ ^ 2 ≤ ‖f - P m‖ ^ 2 + ε := by
    filter_upwards [hnorm (ε / 2) (by positivity),
      (hrest m).eventually (gt_mem_nhds (by linarith :
        ‖f - P m‖ ^ 2 < ‖f - P m‖ ^ 2 + ε / 2))] with i hi hj
    rw [norm_sub_sq_real]
    linarith
  have hPzero : Tendsto (fun m => ‖f - P m‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (((tendsto_const_nhds (x := f)).sub hF).norm.pow 2)
  intro ε hε
  filter_upwards [hPzero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))]
    with m hm
  filter_upwards [hbound m (ε / 2) (by positivity)] with i hi
  have heq : ENNReal.ofReal (‖u i - Q m i‖ ^ 2) =
      ∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i)) := by
    rw [Lp.ofReal_norm_sub_sq_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) ((F m).comp (e i))] with x hx
    change Q m i x = F m (e i x) at hx
    rw [hx]
  rw [← heq]
  apply ENNReal.ofReal_le_ofReal
  linarith
end MeasureTheory
