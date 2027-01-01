/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.LipschitzCompactness
import CheegerColdingNaber.MeasureTheory.VaryingIntegrals

/-! Scalar-function convergence through the actual measured-space realization maps. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace MeasureTheory
/-- Bounded Lipschitz functions on realized varying probability spaces admit a
subsequence whose values, means and second moments converge through the original maps. -/
theorem exists_lipschitz_limit_subseq_with_integrals
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ n, ProbabilityMeasure (X n)) (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n))
    {ν : ProbabilityMeasure Z} (hμ : Tendsto (fun n => (μs n).map (e n)) atTop (𝓝 ν))
    (f : ∀ n, X n → ℝ) {K : ℝ≥0} (hf : ∀ n, LipschitzWith K (f n))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x, |f n x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Z → ℝ,
      LipschitzWith K g ∧ (∀ z, |g z| ≤ B) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : X (φ n),
        |f (φ n) x - g (e (φ n) x)| < ε) ∧
      Tendsto (fun n => ∫ x, f (φ n) x ∂(μs (φ n) : Measure (X (φ n)))) atTop
        (𝓝 (∫ z, g z ∂(ν : Measure Z))) ∧
      Tendsto (fun n => ∫ x, f (φ n) x ^ 2 ∂(μs (φ n) : Measure (X (φ n)))) atTop
        (𝓝 (∫ z, g z ^ 2 ∂(ν : Measure Z))) := by
  obtain ⟨φ, hφ, g, hg, hbg, happ⟩ :=
    exists_lipschitz_limit_subseq_of_isometric_embeddings e he f hf hB hb
  let G : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨g, hg.continuous⟩
  let G2 : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => g z ^ 2, hg.continuous.pow 2⟩
  have hfi (n : ℕ) : Integrable (f n) (μs n : Measure (X n)) :=
    (integrable_const B).mono' (hf n).continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hb n x)
  have hfi2 (n : ℕ) : Integrable (fun x => f n x ^ 2) (μs n : Measure (X n)) := by
    apply (integrable_const (B ^ 2)).mono'
      (((hf n).continuous.pow 2).measurable.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hB] using hb n x)
  refine ⟨φ, hφ, g, hg, hbg, happ, ?_, ?_⟩
  · apply ProbabilityMeasure.tendsto_integral_of_uniform_approximation
      (fun n => μs (φ n)) (fun n => e (φ n))
      (fun n => (he (φ n)).continuous.measurable.aemeasurable)
      (hμ.comp hφ.tendsto_atTop) (fun n => f (φ n)) (fun n => hfi (φ n)) G
    intro ε hε
    exact (happ ε hε).mono fun n hn => Filter.Eventually.of_forall hn
  · apply ProbabilityMeasure.tendsto_integral_of_uniform_approximation
      (fun n => μs (φ n)) (fun n => e (φ n))
      (fun n => (he (φ n)).continuous.measurable.aemeasurable)
      (hμ.comp hφ.tendsto_atTop) (fun n x => f (φ n) x ^ 2) (fun n => hfi2 (φ n)) G2
    intro ε hε
    have hden : 0 < 2 * B + 1 := by positivity
    filter_upwards [happ (ε / (2 * B + 1)) (div_pos hε hden)] with n hn
    apply Filter.Eventually.of_forall
    intro x
    change |f (φ n) x ^ 2 - g (e (φ n) x) ^ 2| < ε
    have hab : |f (φ n) x + g (e (φ n) x)| ≤ 2 * B :=
      (abs_add_le _ _).trans (by linarith [hb (φ n) x, hbg (e (φ n) x)])
    have heq (a b : ℝ) : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [heq]
    have hsmall := (lt_div_iff₀ hden).mp (hn x)
    have hbound := mul_le_mul_of_nonneg_left hab (abs_nonneg (f (φ n) x - g (e (φ n) x)))
    nlinarith [abs_nonneg (f (φ n) x - g (e (φ n) x))]
end MeasureTheory
