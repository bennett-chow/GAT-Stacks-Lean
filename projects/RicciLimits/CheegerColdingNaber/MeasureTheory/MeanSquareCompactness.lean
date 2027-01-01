/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Convex.FiniteApproximation
import CheegerColdingNaber.Topology.MetricSpace.CountableLipschitzCompactness
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Stability of actual mean-square errors under uniform perturbations. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- Uniform perturbations of an approximant control its actual mean-square
error under a probability measure, even without integrability of the target. -/
theorem lintegral_enorm_sub_sq_le_of_uniform_difference
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f F G : X → ℝ) {η : ℝ} (hη : 0 ≤ η) (hFG : ∀ x, |F x - G x| ≤ η) :
    (∫⁻ x, ‖f x - G x‖ₑ ^ 2 ∂μ) ≤
      2 * ∫⁻ x, ‖f x - F x‖ₑ ^ 2 ∂μ + 2 * ENNReal.ofReal (η ^ 2) := by
  have heq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hpoint (x : X) : ‖f x - G x‖ₑ ^ 2 ≤
      2 * ‖f x - F x‖ₑ ^ 2 + 2 * ENNReal.ofReal (η ^ 2) := by
    have hsq : (F x - G x) ^ 2 ≤ η ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hη).mpr (hFG x)
    have h : (f x - G x) ^ 2 ≤ 2 * (f x - F x) ^ 2 + 2 * η ^ 2 := by
      nlinarith [sq_nonneg ((f x - F x) - (F x - G x))]
    simp only [heq]
    convert ENNReal.ofReal_le_ofReal h using 1
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    _ ≤ ∫⁻ x, 2 * ‖f x - F x‖ₑ ^ 2 + 2 * ENNReal.ofReal (η ^ 2) ∂μ :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num)]
      simp

/-- Countably many uniformly Lipschitz approximants with vanishing original
mean-square errors give one subsequence approximable by fixed ambient functions. -/
theorem exists_subseq_uniformly_approximable_in_mean_square
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbabilityMeasure (X i)) {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z]
    (e : ∀ i, X i → Z) (f : ∀ i, X i → ℝ) (A : ℕ → ℕ → Z → ℝ)
    {K : ℕ → ℝ≥0} {B : ℝ} (hLip : ∀ i m, LipschitzWith (K m) (A i m))
    (hB : ∀ i m z, |A i m z| ≤ B) {δ : ℕ → ℝ}
    (hδ : ∀ m, 0 ≤ δ m) (hδlim : Tendsto δ atTop (𝓝 0))
    (herr : ∀ i m, (∫⁻ x, ‖f i x - A i m (e i x)‖ₑ ^ 2 ∂(μ i : Measure (X i))) ≤
      ENNReal.ofReal (δ m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ℕ → Z → ℝ,
      (∀ m, LipschitzWith (K m) (G m)) ∧ (∀ m z, |G m z| ≤ B) ∧
      (∀ m, TendstoUniformly (fun i => A (φ i) m) (G m) atTop) ∧
      ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ i in atTop,
        (∫⁻ x, ‖f (φ i) x - G m (e (φ i) x)‖ₑ ^ 2 ∂(μ (φ i) : Measure (X (φ i)))) ≤
          ENNReal.ofReal ε := by
  obtain ⟨φ, hφ, G, hG, hGB, ht⟩ :=
    exists_tendstoUniformly_subseq_of_countable_lipschitzWith hLip hB
  refine ⟨φ, hφ, G, hG, hGB, ht, ?_⟩
  intro ε hε
  have hsmall : ∀ᶠ m in atTop, δ m < ε / 4 :=
    (tendsto_order.mp hδlim).2 _ (by positivity)
  obtain ⟨m, hm⟩ := hsmall.exists
  let η := Real.sqrt (ε / 4)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hηsq : η ^ 2 = ε / 4 := Real.sq_sqrt (by positivity)
  refine ⟨m, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp (ht m) η hη] with i hi
  have hpert := lintegral_enorm_sub_sq_le_of_uniform_difference (μ (φ i) : Measure (X (φ i)))
    (f (φ i)) (fun x => A (φ i) m (e (φ i) x)) (fun x => G m (e (φ i) x)) hη.le
    (fun x => by simpa only [Real.dist_eq, abs_sub_comm] using (hi (e (φ i) x)).le)
  apply hpert.trans
  have hm0 := hδ m
  calc
    _ ≤ 2 * ENNReal.ofReal (δ m) + 2 * ENNReal.ofReal (η ^ 2) :=
      add_le_add (mul_le_mul' le_rfl (herr (φ i) m)) le_rfl
    _ = ENNReal.ofReal (2 * δ m + 2 * η ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by rw [hηsq]; linarith)

end MeasureTheory
