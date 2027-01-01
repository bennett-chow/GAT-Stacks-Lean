/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.SectionalScalarGap
import RicciFlow.Geometry.Exponential.SectionalScalarSobolev
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Scalar estimates for an explicit compact Riemannian metric

The norm and distance structures used internally are constructed from the
supplied metric. The public statements use its actual distance, gradient
and volume, so they apply directly to a covering pullback or rescaled metric.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.SmoothRiemannianMetric
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates
  Integral.Measure Geometry.Operator Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Scalar variance for the supplied compact metric, with no preselected
ambient distance or fiber norm in the hypotheses. -/
theorem integral_variance_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (hdiam : ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal L)
    (hsmall : 6 * L ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      (16 * (24 : ℝ) ^ Module.finrank ℝ E * L ^ 2) *
        ∫ y, normGradSqFun g f y ∂μ := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    hnorm.isContinuousRiemannianBundle
  let metric : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metric.toPseudoEMetricSpace
  let : @CompleteSpace M metric.toUniformSpace := (RiemannianMetricComplete.of_compact g).complete
  apply integral_norm_sub_average_sq_le_of_sectional_bound g hnorm hK hL hsec ?_ hsmall hf
  intro x y
  rw [← riemannianEDistOf_eq_riemannianEDist g hnorm]
  exact hdiam x y

/-- Normalized scalar Sobolev control for the supplied compact metric.
The measure is its actual Riemannian volume normalized by its own mass. -/
theorem integral_sobolev_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (hdiam : ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal L)
    (hsmall : 10 * L ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let μ := riemannianVolumeMeasure I M g
    let μ₁ := (μ univ)⁻¹ • μ
    (∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ₁) ^ ((p : ℝ)⁻¹) ≤
      modelSobolevEnergyConstant E L p *
        ((∫ y, ‖f y‖ ^ 2 ∂μ₁) + ∫ y, normGradSqFun g f y ∂μ₁) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    hnorm.isContinuousRiemannianBundle
  let metric : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := metric.toPseudoEMetricSpace
  let : @CompleteSpace M metric.toUniformSpace := (RiemannianMetricComplete.of_compact g).complete
  apply integral_norm_rpow_le_of_sectional_bound g hnorm hK hL hsec ?_ hsmall hp hf
  intro x y
  rw [← riemannianEDistOf_eq_riemannianEDist g hnorm]
  exact hdiam x y

end DifferentialGeometry.SmoothRiemannianMetric
