/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CutoffEnergy
import RicciFlow.Analysis.Integration.ProductEnergy

/-!
# Directional and density pairings from two energies

Metric Cauchy--Schwarz produces L1 pairings for smooth fields with finite
energy, without boundedness or finite measure. The normalized density
version uses the actual density derivative and its quadratic energy.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Two actual metric energies control an unbounded smooth directional pairing. -/
theorem integrable_directionalDerivative_of_two_energies
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    (hφ : Integrable (fun x => g.inner x (gradientFun g φ x) (gradientFun g φ x)) μ)
    (hV : Integrable (fun x => g.inner x (V x) (V x)) μ) :
    Integrable (fun x => mvfderiv I φ x (V x)) μ ∧
    (∫ x, |mvfderiv I φ x (V x)| ∂μ) ≤
      Real.sqrt (∫ x, g.inner x (gradientFun g φ x) (gradientFun g φ x) ∂μ) *
      Real.sqrt (∫ x, g.inner x (V x) (V x) ∂μ) := by
  apply integrable_and_integral_abs_le_sqrt_mul_of_sq_le
    (contMDiff_directionalDerivative φ.contMDiff V).continuous.measurable.aestronglyMeasurable
    hφ hV
    (Filter.Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
    (Filter.Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
  exact Filter.Eventually.of_forall fun x => by
    rw [← inner_gradientFun]
    exact g.metric_inner_cauchy_schwarz_sq x _ _

/-- Normalized density-gradient and field energies control the actual weighted drift pairing. -/
theorem integrable_normalizedDensityDerivative_of_energy
    (g : SmoothRiemannianMetric I M) {m : M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hm0 : ∀ x, m x ≠ 0)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (μ : Measure M)
    (hmE : Integrable (fun x => g.inner x (gradientFun g m x) (gradientFun g m x) /
      (m x) ^ 2) μ)
    (hV : Integrable (fun x => g.inner x (V x) (V x)) μ) :
    Integrable (fun x => mvfderiv I m x (V x) / m x) μ ∧
    (∫ x, |mvfderiv I m x (V x) / m x| ∂μ) ≤
      Real.sqrt (∫ x, g.inner x (gradientFun g m x) (gradientFun g m x) / (m x) ^ 2 ∂μ) *
      Real.sqrt (∫ x, g.inner x (V x) (V x) ∂μ) := by
  have hs := ((contMDiff_directionalDerivative hm V).div₀ hm hm0).continuous
  apply integrable_and_integral_abs_le_sqrt_mul_of_sq_le
    hs.measurable.aestronglyMeasurable hmE hV
    (Filter.Eventually.of_forall fun x =>
      div_nonneg (metric_inner_self_nonneg g x _) (sq_nonneg (m x)))
    (Filter.Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.div_apply]
    rw [div_pow, ← inner_gradientFun]
    simpa only [div_mul_eq_mul_div] using
      div_le_div_of_nonneg_right (g.metric_inner_cauchy_schwarz_sq x (gradientFun g m x) (V x))
        (sq_nonneg (m x))
end DifferentialGeometry.Geometry.Operator

