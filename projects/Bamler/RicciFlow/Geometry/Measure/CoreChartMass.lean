/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreMass
import RicciFlow.Geometry.Measure.ChartMass
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenChartTimeJets

/-! # Actual original coordinate mass under exact core geometry -/

noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Measure
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩

omit [FiniteDimensional ℝ F] [NormedSpace ℝ F] [NormedAddCommGroup F]
    [TopologicalSpace H'] [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
    [I.Boundaryless] [SigmaCompactSpace M] in
/-- Open restriction preserves the actual original coordinate volume density
on the restricted chart target. -/
theorem chartDensity_restrictOpen_on_target
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (p : U) {y : E} (hy : y ∈ (extChartAt I p).target) :
    chartDensityOnE (g.restrictOpen U) p y = chartDensityOnE g (p : M) y := by
  have hgram : (Matrix.of (fun i j => chartGramOnE (g.restrictOpen U) p i j y)) =
      Matrix.of (fun i j => chartGramOnE g (p : M) i j y) := by
    ext i j
    exact chartGramOnE_restrictOpen_on_target g U p hy i j
  exact congrArg (fun A => Real.sqrt (Matrix.det A)) hgram

/-- The actual original Euclidean chart density converts core pullback mass
into a bound by the ambient target mass. The chart inverse on the open subtype
agrees with the fixed ambient chart inverse throughout the integration region. -/
theorem lintegral_euclidean_core_chart_le
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    (p : U) {A Q : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hQ : IsCompact Q) (hQt : (toEuclidean (E := E)) ⁻¹' Q ⊆ (extChartAt I p).target)
    (hAQ : A ⊆ Q) (f : N → ℝ) (hf : Measurable f) :
    (∫⁻ z in A, ENNReal.ofReal
      (f (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm z))).val *
        chartDensityOnE g (p : M) ((toEuclidean (E := E)).symm z))) ≤
      ∫⁻ y, ENNReal.ofReal (f y) ∂riemannianVolumeMeasure J N G := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hmeas : Measurable (fun y : U => f (Φ y).val) :=
    hf.comp (continuous_subtype_val.comp Φ.continuous).measurable
  have hbound := (lintegral_euclidean_chartDensity_le (g.restrictOpen U)
    p hQ hQt Subset.rfl (fun y => f (Φ y).val) hmeas).trans
      (RicciFlow.Geometry.Metric.lintegral_core_le_of_pullback_metric
        g G U V Φ hmetric (fun y => ENNReal.ofReal (f y)))
  apply (lintegral_mono_set hAQ).trans
  convert hbound using 1
  apply setLIntegral_congr_fun hQ.measurableSet
  intro z hz
  have hzt : (toEuclidean (E := E)).symm z ∈ (extChartAt I p).target :=
    hQt (by simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz)
  dsimp only
  rw [chartDensity_restrictOpen_on_target g U p hzt]
end RicciFlow.Geometry.Measure
