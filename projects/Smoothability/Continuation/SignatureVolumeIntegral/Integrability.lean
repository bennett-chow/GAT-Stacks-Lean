import Continuation.SignatureVolumeIntegral.Volume
import Continuation.SignatureIntrinsicDensity.All
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Integrability of the actual signature density for the original metric measure. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Integral.Measure MeasureTheory Set
open scoped Manifold ContDiff
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The intrinsic signature density is integrable on every compact subset for
the unchanged original volume measure. -/
theorem integrableOn_metricSignatureDensity4_of_isCompact [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    {K : Set M} (hK : IsCompact K) :
    IntegrableOn (metricSignatureDensity4 g o) K
      (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  exact (metricSignatureDensity4_contMDiff g o).continuous.continuousOn.integrableOn_compact hK

/-- Integrability on a compact manifold is derived from its actual smooth
metric and orientation, with no additional analytic premise. -/
theorem integrable_metricSignatureDensity4 [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    Integrable (metricSignatureDensity4 g o)
      (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) := by
  simpa using integrableOn_metricSignatureDensity4_of_isCompact g o isCompact_univ

/-- Opposite orientation reverses the original-volume integral of the
intrinsic signature density. The volume itself is orientation independent. -/
theorem integral_metricSignatureDensity4_opposite [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    (∫ x, metricSignatureDensity4 g o.opposite x ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) =
      -(∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g) := by
  simp only [metricSignatureDensity4_opposite, integral_neg]

end IndexTheory
