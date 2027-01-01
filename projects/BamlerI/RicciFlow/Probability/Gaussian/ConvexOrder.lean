/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.Hinge
import RicciFlow.MeasureTheory.Integral.ConvexOrder

/-!
# Gaussian convex order from measurable-set profile bounds

ER-PROB-convex-order, integrated EntropyRevision iteration136. Arbitrary
probability spaces and finite convex functions; infinite positive expectations
are included through the actual nonnegative affine residual. No heat-kernel
existence, pseudolocality or nonatomicity input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- Bamler blueprint ER-PROB-convex-order in its extended expectation form.
The convex residual is nonnegative by the canonical supporting affine function;
no integrability of its positive part and no nonatomicity are assumed. -/
theorem gaussian_convex_order_of_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ) (hmean : (∫ x, q x ∂μ) = 0)
    {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A))
    {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ univ Ψ) :
    (∫⁻ x, ENNReal.ofReal (Ψ (q x) - Ψ 0 - derivWithin Ψ (Ioi 0) 0 * q x) ∂μ) ≤
      ∫⁻ y, ENNReal.ofReal (Ψ y - Ψ 0 - derivWithin Ψ (Ioi 0) 0 * y)
        ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
  have hi : Integrable (fun y : ℝ => y) (gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ (1 : ℝ≥0)) (memLp_id_gaussianReal 1)
  exact lintegral_convex_residual_le_of_hinge hq hi
    (by simpa only [integral_id_gaussianReal] using hmean)
    (integral_hinge_le_gaussian_of_set_bound hm hq hσ hset) hΨ

end ProbabilityTheory

namespace ProbabilityTheory

/-- The ordinary-integral Gaussian convex-order corollary proves integrability, rather than
silently using the totalized integral for a nonintegrable convex function. -/
theorem integrable_and_integral_gaussian_convex_order_of_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ) (hmean : (∫ x, q x ∂μ) = 0)
    {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A))
    {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ univ Ψ)
    (hfin : Integrable Ψ (gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)))) :
    Integrable (fun x => Ψ (q x)) μ ∧
      (∫ x, Ψ (q x) ∂μ) ≤ ∫ y, Ψ y ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
  have hi : Integrable (fun y : ℝ => y) (gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ (1 : ℝ≥0)) (memLp_id_gaussianReal 1)
  exact integrable_and_integral_convex_le_of_hinge hq hi
    (by simpa only [integral_id_gaussianReal] using hmean)
    (integral_hinge_le_gaussian_of_set_bound hm hq hσ hset) hΨ hfin

/-- Nonnegative convex Gaussian comparison from the original set bounds; infinity is allowed. -/
theorem lintegral_nonneg_gaussian_convex_order_of_set_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → ℝ} (hm : Measurable q) (hq : Integrable q μ) (hmean : (∫ x, q x ∂μ) = 0)
    {σ : ℝ} (hσ : 0 < σ)
    (hset : ∀ A : Set Ω, MeasurableSet A →
      (∫ x in A, q x ∂μ) ≤ σ * standardGaussianProfile (μ.real A))
    {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ univ Ψ) (hn : ∀ x, 0 ≤ Ψ x) :
    (∫⁻ x, ENNReal.ofReal (Ψ (q x)) ∂μ) ≤
      ∫⁻ y, ENNReal.ofReal (Ψ y) ∂gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ)) := by
  have hi : Integrable (fun y : ℝ => y) (gaussianReal 0 (NNReal.mk (σ^2) (sq_nonneg σ))) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ (1 : ℝ≥0)) (memLp_id_gaussianReal 1)
  exact lintegral_nonneg_convex_le_of_hinge hq hi
    (by simpa only [integral_id_gaussianReal] using hmean)
    (integral_hinge_le_gaussian_of_set_bound hm hq hσ hset) hΨ hn

end ProbabilityTheory
