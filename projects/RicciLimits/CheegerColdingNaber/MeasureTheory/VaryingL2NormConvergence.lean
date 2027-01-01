/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.DoubleApproximation
import CheegerColdingNaber.MeasureTheory.L2SquareIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Real.Sqrt

/-! Norm convergence from actual mean-square realization approximation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MeasureTheory

/-- Double mean-square approximation through the original probability maps
implies convergence of the canonical L2 norms to the norm of the same limit class. -/
theorem tendsto_norm_of_mean_square_realization
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μs : ∀ i, ProbabilityMeasure (X i))
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μs i : Measure (X i)))
    (j : Y → Z) (hj : AEMeasurable j μ) (ν : ProbabilityMeasure Z)
    (hmap : μ.map j = (ν : Measure Z))
    (hν : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (F : ℕ → Z → ℝ) (hF : ∀ m, Continuous (F m))
    (a : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ)
    (hFa : ∀ m, a m =ᵐ[μ] fun y => F m (j y)) (ha : Tendsto a atTop (𝓝 f))
    (u : ∀ i, Lp ℝ 2 (μs i : Measure (X i)))
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤ ENNReal.ofReal ε) :
    Tendsto (fun i => ‖u i‖) atTop (𝓝 ‖f‖) := by
  let H (m : ℕ) : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨F m, hF m⟩
  have hmem (m i : ℕ) : MemLp (fun x => F m (e i x)) 2 (μs i : Measure (X i)) :=
    MemLp.of_bound ((hF m).measurable.comp_aemeasurable (he i)).aestronglyMeasurable
      ‖H m‖ (Eventually.of_forall fun x => (H m).norm_coe_le_norm (e i x))
  let A (m i : ℕ) : Lp ℝ 2 (μs i : Measure (X i)) := (hmem m i).toLp _
  have hA (m : ℕ) : Tendsto (fun i => ‖A m i‖) atTop (𝓝 ‖a m‖) := by
    let Q : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun z => F m z ^ 2, (hF m).pow 2⟩
    have hsource (i : ℕ) : (∫ z, Q z ∂((μs i).map (e i) : Measure Z)) = ‖A m i‖ ^ 2 := by
      calc
        _ = ∫ x, Q (e i x) ∂(μs i : Measure (X i)) :=
          integral_map (he i) Q.continuous.measurable.aestronglyMeasurable
        _ = _ := by
          rw [Lp.norm_sq_eq_integral_sq]
          apply integral_congr_ae
          filter_upwards [(hmem m i).coeFn_toLp] with x hx
          change F m (e i x) ^ 2 = A m i x ^ 2
          rw [show A m i x = F m (e i x) from hx]
    have htarget : (∫ z, Q z ∂(ν : Measure Z)) = ‖a m‖ ^ 2 := by
      rw [← hmap, integral_map hj Q.continuous.measurable.aestronglyMeasurable,
        Lp.norm_sq_eq_integral_sq]
      apply integral_congr_ae
      filter_upwards [hFa m] with x hx
      change F m (j x) ^ 2 = a m x ^ 2
      rw [hx]
    have hs : Tendsto (fun i => ‖A m i‖ ^ 2) atTop (𝓝 (‖a m‖ ^ 2)) := by
      simpa only [hsource, htarget] using
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν Q
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hs
  apply Filter.tendsto_of_double_approximation hA
    (show Tendsto (fun m => ‖a m‖) atTop (𝓝 ‖f‖) from (continuous_norm.tendsto f).comp ha)
  intro ε hε
  filter_upwards [herr (ε ^ 2 / 4) (by positivity)] with m hm
  filter_upwards [hm] with i hi
  have heq : ENNReal.ofReal (‖u i - A m i‖ ^ 2) =
      ∫⁻ x, ‖u i x - F m (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i)) := by
    rw [Lp.ofReal_norm_sub_sq_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [(hmem m i).coeFn_toLp] with x hx
    rw [show A m i x = F m (e i x) from hx]
  have hsq : ‖u i - A m i‖ ^ 2 ≤ ε ^ 2 / 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (heq.trans_le hi)
  have hnorm : ‖u i - A m i‖ < ε := by nlinarith [norm_nonneg (u i - A m i)]
  have hdist : dist ‖u i‖ ‖A m i‖ ≤ ‖u i - A m i‖ := by
    simpa only [Real.dist_eq] using abs_norm_sub_norm_le (u i) (A m i)
  exact hdist.trans_lt hnorm
end MeasureTheory
