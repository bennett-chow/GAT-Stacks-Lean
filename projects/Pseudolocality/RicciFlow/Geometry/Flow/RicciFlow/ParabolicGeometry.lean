/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ParabolicScaling
import RicciFlow.Geometry.Curvature.Metric.NormScaling
import RicciFlow.Geometry.Exponential.Scaling
import RicciFlow.Geometry.Comparison.Isoperimetry.Scaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling

/-! # Geometric laws for one actual parabolically rescaled Ricci flow -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Integration.Measure RicciFlow.Geometry.Exponential
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One explicit parabolic rescaling has the exact source flow, connection,
volume, area, distance, curvature and all curvature-derivative laws. Completeness
and the extended intrinsic injectivity radius are transported on complete slices.
The injectivity equation retains infinite values. -/
theorem IsRicciFlowOn.parabolic_geometry
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : IsRicciFlowOn g J) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsRicciFlowOn (fun s => scaleMetric c hc (g (t₀ + s / c)))
      ((fun s => t₀ + s / c) ⁻¹' J) ∧
    ∀ s : ℝ,
      let q := g (t₀ + s / c)
      let q' := scaleMetric c hc q
      LeviCivita q' = LeviCivita q ∧
      riemannianVolumeMeasure I M q' =
        ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E • riemannianVolumeMeasure I M q ∧
      (∀ Ω : Set M, boundaryArea q' Ω =
        ENNReal.ofReal (Real.sqrt c) ^ (Module.finrank ℝ E - 1) * boundaryArea q Ω) ∧
      (∀ x y : M, riemannianEDistOf q' x y =
        ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf q x y) ∧
      (∀ x : M, metricScalarAt q' x = c⁻¹ * metricScalarAt q x) ∧
      (∀ x : M, normSq0S q' x 4 (metricRm04At q' x) =
        c⁻¹ ^ 2 * normSq0S q x 4 (metricRm04At q x)) ∧
      (∀ x : M, Real.sqrt (normSq0S q' x 4 (metricRm04At q' x)) =
        c⁻¹ * Real.sqrt (normSq0S q x 4 (metricRm04At q x))) ∧
      (∀ j : ℕ, ∀ x : M, curvDerivNorm j q' x = curvDerivNorm j q x /
        (c * Real.sqrt c ^ j)) ∧
      (∀ hq : RiemannianMetricComplete q,
        RiemannianMetricComplete q' ∧ ∀ p : M,
        intrinsicInjectivityRadiusOf q' (hq.scaleMetric c hc) p =
          ENNReal.ofReal (Real.sqrt c) * intrinsicInjectivityRadiusOf q hq p) := by
  refine ⟨hg.parabolic c hc t₀, ?_⟩
  intro s
  dsimp only
  exact ⟨lcConn_scaleMetric c hc _, volume_scaleMetric c hc _,
    boundaryArea_scaleMetric _ c hc, edistOf_scale c hc _,
    metricScalarAt_scaleMetric c hc _,
    RicciFlow.Geometry.Curvature.rmNormSq_scaleMetric _ c hc,
    RicciFlow.Geometry.Curvature.rmNorm_scaleMetric _ c hc,
    curvDerivNorm_scaleMetric _ c hc,
    fun hq => ⟨hq.scaleMetric c hc, intrinsicInjectivityRadiusOf_scaleMetric c hc _ hq⟩⟩

end RicciFlow.Geometry.Flow
