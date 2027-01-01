/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Finiteness of actual Riemannian ball volumes -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Integration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every finite-radius open ball in an actual complete slice has finite
Riemannian volume. The radius may be zero or negative. -/
theorem riemannianBall_volume_ne_top (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete g) (p : M) (r : ℝ) :
    riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≠ ⊤ := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply ne_top_of_le_ne_top ((hcomplete.closedEBall_isCompact p r).measure_lt_top
    (μ := riemannianVolumeMeasure (I := I) (M := M) g) |>.ne)
  apply measure_mono
  intro x hx
  change riemannianEDistOf g p x ≤ ENNReal.ofReal r
  exact le_of_lt hx

end RicciFlow.Geometry.Integration
