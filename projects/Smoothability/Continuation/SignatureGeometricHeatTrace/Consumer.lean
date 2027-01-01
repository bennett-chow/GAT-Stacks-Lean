import Continuation.SignatureGeometricHeatTrace.Signature

/-! Reversing the tangent orientation reverses the integrated geometric kernel trace. -/
noncomputable section
open DifferentialGeometry MeasureTheory IndexTheory IndexTheory.Analysis Smoothability
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open DifferentialGeometry.Integral.Measure
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (∫ x, LinearMap.trace ℝ (TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o.opposite x).comp
        (twoFormHeatKernel g o.opposite t ht x x)).toLinearMap ∂riemannianVolumeMeasure I₄ M g) =
    -(∫ x, LinearMap.trace ℝ (TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o s hs x x)).toLinearMap ∂riemannianVolumeMeasure I₄ M g) := by
  rw [integral_twoFormHeatKernel_starTrace_eq_signature g o.opposite ht,
    integral_twoFormHeatKernel_starTrace_eq_signature g o hs]
  have h : intersectionSignature (tangentOrientedIntegralClass o.opposite)
      (tangentOrientedIntegralClass_isFundamental o.opposite) =
      -intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) := by
    simpa only [tangentOrientedIntegralClass_opposite] using!
      intersectionSignature_neg (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o)
  exact_mod_cast h
