/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.RicciPoincare
import Mathlib.Probability.Moments.Variance

/-! # Positive-Ricci Poincare for normalized Riemannian volume -/

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry ProbabilityTheory
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Laplacian
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The compact Ricci Poincare inequality expressed using actual normalized
Riemannian volume and its variance. The normalization factor is explicit. -/
theorem curvature_mul_variance_le_gradient_normalized_volume
    (g : SmoothRiemannianMetric I M) {κ : ℝ} (hκ : 0 < κ)
    (hRic : ∀ x : M, ∀ X : TangentSpace I x,
      κ * g.inner x X X ≤ ricciTensor g x X X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    let ν := (μ Set.univ)⁻¹ • μ
    κ * variance f ν ≤ ∫ x, normGradSqFun g f x ∂ν := by
  let μ := riemannianVolumeMeasure I M g
  let ν := (μ Set.univ)⁻¹ • μ
  have hp := integral_centered_sq_le_gradient_of_ricci_lower_bound g hκ hRic hf
  have hh := mul_le_mul_of_nonneg_left hp (ENNReal.toReal_nonneg (a := (μ Set.univ)⁻¹))
  change κ * variance f ν ≤ ∫ x, normGradSqFun g f x ∂ν
  rw [variance_eq_integral hf.continuous.measurable.aemeasurable]
  change κ * (∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂ν) ≤ ∫ x, normGradSqFun g f x ∂ν
  simp only [ν, integral_smul_measure, smul_eq_mul]
  convert hh using 1
  ring

end DifferentialGeometry.Analysis.Laplacian
