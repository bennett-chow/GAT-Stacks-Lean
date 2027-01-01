/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.VaryingIntegrals
import Mathlib.Probability.Moments.Variance

/-! Second moments and variances through the original varying probability maps. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace MeasureTheory.ProbabilityMeasure

private theorem integral_variance_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {v : α → ℝ} (hv : MemLp v 2 μ) :
    (∫ x, (v x - ∫ y, v y ∂μ) ^ 2 ∂μ) =
      (∫ x, v x ^ 2 ∂μ) - (∫ x, v x ∂μ) ^ 2 := by
  rw [← ProbabilityTheory.variance_eq_integral hv.aemeasurable,
    ProbabilityTheory.variance_eq_sub hv]
  rfl


/-- Uniform approximation to one bounded continuous function transports actual
second moments through weakly converging probability maps. -/
theorem tendsto_integral_sq_of_uniform_approximation
    {ι Z : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {l : Filter ι} (μs : ∀ i, ProbabilityMeasure (X i))
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μs i : Measure (X i)))
    {ν : ProbabilityMeasure Z} (hμ : Tendsto (fun i => (μs i).map (e i)) l (𝓝 ν))
    (f : ∀ i, X i → ℝ) (hf : ∀ i, MemLp (f i) 2 (μs i : Measure (X i)))
    (g : Z →ᵇ ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure (X i)),
      |f i x - g (e i x)| < ε) :
    Tendsto (fun i => ∫ x, f i x ^ 2 ∂(μs i : Measure (X i))) l
      (𝓝 (∫ z, g z ^ 2 ∂(ν : Measure Z))) := by
  suffices h : Tendsto (fun i => ∫ x, f i x ^ 2 ∂(μs i : Measure (X i))) l
      (𝓝 (∫ z, (g ^ 2) z ∂(ν : Measure Z))) by
    simpa only [BoundedContinuousFunction.coe_pow, Pi.pow_apply] using h
  apply tendsto_integral_of_uniform_approximation μs e he hμ
    (fun i x => f i x ^ 2) (fun i => (hf i).integrable_sq) (g ^ 2)
  intro ε hε
  let δ := min 1 (ε / (2 * (2 * ‖g‖ + 1)))
  have hC : 0 < 2 * ‖g‖ + 1 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [happrox δ hδ] with i hi
  filter_upwards [hi] with x hx
  have hb : |g (e i x)| ≤ ‖g‖ := g.norm_coe_le_norm _
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (2 * ‖g‖ + 1) ≤ ε / 2 := by
    have h := min_le_right (1 : ℝ) (ε / (2 * (2 * ‖g‖ + 1)))
    dsimp only [δ]
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * (2 * ‖g‖ + 1))).mp h
    nlinarith
  have ha : |f i x| ≤ 1 + ‖g‖ := by
    have h := abs_add_le (f i x - g (e i x)) (g (e i x))
    rw [sub_add_cancel] at h
    linarith
  have hab : |f i x + g (e i x)| ≤ 2 * ‖g‖ + 1 :=
    (abs_add_le _ _).trans (by linarith)
  simp only [BoundedContinuousFunction.coe_pow, Pi.pow_apply]
  change |f i x ^ 2 - g (e i x) ^ 2| < ε
  rw [sq_sub_sq, abs_mul, mul_comm]
  calc
    _ ≤ |f i x - g (e i x)| * (2 * ‖g‖ + 1) :=
      mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    _ < δ * (2 * ‖g‖ + 1) := mul_lt_mul_of_pos_right hx hC
    _ ≤ ε / 2 := hδε
    _ < ε := by linarith

/-- Variances about the actual varying means converge through the same maps. -/
theorem tendsto_integral_variance_of_uniform_approximation
    {ι Z : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {l : Filter ι} (μs : ∀ i, ProbabilityMeasure (X i))
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μs i : Measure (X i)))
    {ν : ProbabilityMeasure Z} (hμ : Tendsto (fun i => (μs i).map (e i)) l (𝓝 ν))
    (f : ∀ i, X i → ℝ) (hf : ∀ i, MemLp (f i) 2 (μs i : Measure (X i)))
    (g : Z →ᵇ ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure (X i)),
      |f i x - g (e i x)| < ε) :
    Tendsto (fun i => ∫ x, (f i x - ∫ y, f i y ∂(μs i : Measure (X i))) ^ 2
      ∂(μs i : Measure (X i))) l
      (𝓝 (∫ z, (g z - ∫ w, g w ∂(ν : Measure Z)) ^ 2 ∂(ν : Measure Z))) := by
  have hmean := tendsto_integral_of_uniform_approximation μs e he hμ f
    (fun i => (hf i).integrable (by norm_num)) g happrox
  have hsq := tendsto_integral_sq_of_uniform_approximation μs e he hμ f hf g happrox
  have hg : MemLp g 2 (ν : Measure Z) := MemLp.of_bound
    g.continuous.measurable.aestronglyMeasurable ‖g‖
    (Eventually.of_forall g.norm_coe_le_norm)
  simp_rw [integral_variance_eq hg, integral_variance_eq (hf _)]
  exact hsq.sub (hmean.pow 2)
end MeasureTheory.ProbabilityMeasure
