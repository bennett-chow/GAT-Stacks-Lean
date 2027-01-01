/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ContinuousCoefficientStrongLimit
import CheegerColdingNaber.MeasureTheory.ContinuousL2Tests
import CheegerColdingNaber.Analysis.InnerProductSpace.VaryingPairing

/-! Actual mean-square errors transport integrals through weak probability maps. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
namespace MeasureTheory

/-- Actual mean-square convergence to a continuous transported field, together
with weak probability transport, gives convergence of the actual integrals. -/
theorem tendsto_integral_of_continuous_mean_square_error
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, C(X i, ℝ)) (F : C(Z, ℝ))
    (hf : Tendsto (fun i => ∫ x, (f i x - F (e i x)) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0)) :
    Tendsto (fun i => ∫ x, f i x ∂(μs i : Measure (X i)))
      atTop (𝓝 (∫ z, F z ∂(ν : Measure Z))) := by
  let fL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (f i)
  let FL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ (F.comp (e i))
  let oneL (i : ℕ) := ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ
    (ContinuousMap.const (X i) (1 : ℝ))
  have heq (i : ℕ) (T : C(X i, ℝ)) :
      inner ℝ (oneL i) (ContinuousMap.toLp 2 (μs i : Measure (X i)) ℝ T) =
        ∫ x, T x ∂(μs i : Measure (X i)) := by
    rw [inner_continuous_toLp_eq_integral]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μs i : Measure (X i))
      (𝕜 := ℝ) (ContinuousMap.const (X i) (1 : ℝ))] with x hx
    change oneL i x = 1 at hx
    rw [hx, one_mul]
  have hone : ∀ᶠ i in atTop, ‖oneL i‖ ≤ 1 := by
    apply Eventually.of_forall
    intro i
    have hh : ‖oneL i‖ ^ 2 = 1 := by
      dsimp only [oneL]
      rw [norm_sq_continuous_toLp_eq_integral]
      simp
    nlinarith [norm_nonneg (oneL i)]
  have hsq (i : ℕ) : ‖fL i - FL i‖ ^ 2 =
      ∫ x, (f i x - F (e i x)) ^ 2 ∂(μs i : Measure (X i)) := by
    dsimp only [fL, FL]
    rw [← map_sub, norm_sq_continuous_toLp_eq_integral]
    rfl
  have hnorm : Tendsto (fun i => ‖fL i - FL i‖) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => ‖fL i - FL i‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [hsq] using hf
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hh.sqrt
  let B : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact F
  have hmap (i : ℕ) : (∫ z, B z ∂((μs i).map (e i) : Measure Z)) =
      ∫ x, F (e i x) ∂(μs i : Measure (X i)) :=
    integral_map (e i).continuous.measurable.aemeasurable
      B.continuous.measurable.aestronglyMeasurable
  have hfix : Tendsto (fun i => inner ℝ (oneL i) (FL i)) atTop
      (𝓝 (∫ z, F z ∂(ν : Measure Z))) := by
    simpa only [FL, heq, ContinuousMap.comp_apply, hmap] using!
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ B
  have hh := tendsto_inner_of_norm_sub_zero oneL fL FL hone hnorm hfix
  simpa only [fL, heq] using hh

/-- The same mean-square control transports every continuous ambient weighted
integral, so it also gives weak convergence of the corresponding signed densities. -/
theorem tendsto_weighted_integral_of_continuous_mean_square_error
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    (f : ∀ i, C(X i, ℝ)) (F : C(Z, ℝ))
    (hf : Tendsto (fun i => ∫ x, (f i x - F (e i x)) ^ 2 ∂(μs i : Measure (X i)))
      atTop (𝓝 0)) (T : C(Z, ℝ)) :
    Tendsto (fun i => ∫ x, T (e i x) * f i x ∂(μs i : Measure (X i)))
      atTop (𝓝 (∫ z, T z * F z ∂(ν : Measure Z))) := by
  have herror := tendsto_integral_sq_continuous_product_sub μs e
    (fun i => T.comp (e i)) (fun i => f i - F.comp (e i)) T 0
    (fun ε hε => Eventually.of_forall fun _ _ => by
      simpa only [ContinuousMap.comp_apply, sub_self, abs_zero] using hε)
    (by simpa only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, sub_zero] using hf)
  apply tendsto_integral_of_continuous_mean_square_error μs e hμ
    (fun i => T.comp (e i) * f i) (T * F)
  simpa only [ContinuousMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    zero_mul, sub_zero, mul_sub] using herror
end MeasureTheory
