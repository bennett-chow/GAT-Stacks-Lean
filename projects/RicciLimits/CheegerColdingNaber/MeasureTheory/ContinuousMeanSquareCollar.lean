/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingL2Collar
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport
import CheegerColdingNaber.MeasureTheory.L2SquareIntegral
import CheegerColdingNaber.MeasureTheory.ContinuousCoefficientStrongLimit

/-! Collar localization for continuous fields with actual mean-square errors. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- Mean-square convergence to a continuous field supported in the limiting
closed ball forces squared mass on every separated moving outer collar to
vanish. The conclusion uses the original source fields and probabilities. -/
theorem tendsto_collar_integral_sq_zero_of_continuous_mean_square_error
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, C(X i, ℝ)) (F : C(Z, ℝ))
    (hf : Tendsto (fun i => ∫ x, (f i x - F (e i x)) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0))
    (p : Z) (ps : ℕ → Z) (hp : Tendsto ps atTop (𝓝 p)) {r a : ℝ} (hra : r < a)
    (hzero : ∀ᵐ z ∂(ν : Measure Z), r < dist p z → F z = 0) :
    Tendsto (fun i => ∫ x in {x | a ≤ dist (ps i) (e i x)}, (f i x) ^ 2
      ∂(μs i : Measure (X i))) atTop (𝓝 0) := by
  let u (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (f i)
  let v (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (F.comp (e i))
  let fL := ContinuousMap.toLp 2 (ν : Measure Z) ℝ F
  have hsq (i : ℕ) : ‖u i - v i‖ ^ 2 =
      ∫ x, (f i x - F (e i x)) ^ 2 ∂(μs i : Measure (X i)) := by
    dsimp only [u, v]
    rw [← map_sub, norm_sq_continuous_toLp_eq_integral]
    rfl
  have herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ᶠ i in atTop,
      (∫⁻ x, ‖u i x - F (e i x)‖ₑ ^ 2 ∂(μs i : Measure (X i))) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    apply Eventually.of_forall
    intro _
    filter_upwards [hf.eventually (gt_mem_nhds hε)] with i hi
    calc
      _ = ENNReal.ofReal (‖u i - v i‖ ^ 2) := by
        rw [Lp.ofReal_norm_sub_sq_eq_lintegral]
        apply lintegral_congr_ae
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
          (𝕜 := ℝ) (F.comp (e i))] with x hx
        change v i x = F (e i x) at hx
        rw [hx]
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by rw [hsq]; exact hi.le)
  have hz : ∀ᵐ z ∂(ν : Measure Z), r < dist p z → fL z = 0 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (ν : Measure Z) (𝕜 := ℝ) F,
      hzero] with z hz hzero'
    intro hdist
    exact hz.trans (hzero' hdist)
  have h := tendsto_collar_integral_sq_zero_of_mean_square_realization μs
    (ν : Measure Z) (fun i => e i) (fun i => (e i).continuous.measurable)
    id aemeasurable_id ν (by simp) hμ (fun _ => F) (fun _ => F.continuous)
    (fun _ => fL) fL (fun _ => ContinuousMap.coeFn_toLp (p := 2) (ν : Measure Z)
      (𝕜 := ℝ) F) tendsto_const_nhds u herr p ps hp hra hz
  have heq (i : ℕ) :
      (∫ x in {x | a ≤ dist (ps i) (e i x)}, (u i x) ^ 2 ∂(μs i : Measure (X i))) =
        ∫ x in {x | a ≤ dist (ps i) (e i x)}, (f i x) ^ 2 ∂(μs i : Measure (X i)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ContinuousMap.coeFn_toLp (p := 2)
      (μs i : Measure (X i)) (𝕜 := ℝ) (f i))] with x hx
    change u i x = f i x at hx
    rw [hx]
  simpa only [heq] using h

/-- Uniform approximation to a continuous supported target gives vanishing
actual source squared mass on separated moving outer collars. -/
theorem tendsto_collar_integral_sq_zero_of_uniform_approximation
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, C(X i, ℝ)) (F : C(Z, ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |f i x - F (e i x)| < ε)
    (p : Z) (ps : ℕ → Z) (hp : Tendsto ps atTop (𝓝 p)) {r a : ℝ} (hra : r < a)
    (hzero : ∀ᵐ z ∂(ν : Measure Z), r < dist p z → F z = 0) :
    Tendsto (fun i => ∫ x in {x | a ≤ dist (ps i) (e i x)}, (f i x) ^ 2
      ∂(μs i : Measure (X i))) atTop (𝓝 0) := by
  apply tendsto_collar_integral_sq_zero_of_continuous_mean_square_error
    μs e hμ f F _ p ps hp hra hzero
  have h := tendsto_integral_sq_continuous_product_sub μs e f
    (fun i => ContinuousMap.const (X i) (1 : ℝ)) F 1 hf (by simp)
  simpa only [ContinuousMap.const_apply, mul_one, one_mul] using h

end MeasureTheory
