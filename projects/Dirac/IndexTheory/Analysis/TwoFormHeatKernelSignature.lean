import IndexTheory.Analysis.TwoFormHeatKernelStarTrace
import IndexTheory.Analysis.TwoFormStarHeatDensity

/-! # The integrated star trace of the actual two-form heat kernel -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem trace_density (t : ℝ) (ht : 0 < t) :
    (fun x => LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap) = twoFormStarHeatDensity g o t := by
  funext x
  exact twoFormHeatKernel_starTrace_eq_tsum g o t ht x

/-- The star trace of the actual diagonal kernel is continuous at positive time. -/
theorem continuous_twoFormHeatKernel_starTrace (t : ℝ) (ht : 0 < t) :
    Continuous (fun x => LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap) := by
  rw [trace_density g o t ht]
  exact continuous_twoFormStarHeatDensity g o ht

/-- The actual diagonal star trace is integrable against Riemannian volume. -/
theorem integrable_twoFormHeatKernel_starTrace (t : ℝ) (ht : 0 < t) :
    Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [trace_density g o t ht]
  exact integrable_twoFormStarHeatDensity g o ht

/-- At every positive time the integral of star composed with the actual
heat kernel equals the signature of the de Rham wedge pairing. -/
theorem integral_twoFormHeatKernel_starTrace_eq_deRham_signature (t : ℝ) (ht : 0 < t) :
    (∫ x, LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) := by
  rw [trace_density g o t ht]
  exact integral_twoFormStarHeatDensity_eq_deRham_signature g o ht

end IndexTheory.Analysis
