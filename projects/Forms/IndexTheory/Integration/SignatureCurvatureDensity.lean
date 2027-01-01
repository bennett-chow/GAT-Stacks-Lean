import IndexTheory.Geometry.SignatureCurvatureDensity4
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrability of the intrinsic signature curvature density -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure
open MeasureTheory Set
open scoped Manifold ContDiff
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical curvature density is integrable on each compact subset. -/
theorem integrableOn_metricSignatureDensity4_of_isCompact [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    {K : Set M} (hK : IsCompact K) :
    IntegrableOn (metricSignatureDensity4 g o) K
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (metricSignatureDensity4_contMDiff g o).continuous.continuousOn.integrableOn_compact hK

/-- On a compact four-manifold, integrability is a conclusion of the metric
and orientation; it is not an additional analytic input. -/
theorem integrable_metricSignatureDensity4 [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    Integrable (metricSignatureDensity4 g o)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g) := by
  simpa using integrableOn_metricSignatureDensity4_of_isCompact g o isCompact_univ

end IndexTheory
