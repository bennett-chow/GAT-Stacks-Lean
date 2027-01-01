import Continuation.SignatureGeometricHeatTrace.Fubini
import Continuation.SignatureGeometricHeatTrace.StarTrace
import Continuation.SignatureAbsoluteHeatTrace.Trace

/-! Integrating the actual finite-fiber diagonal Hodge-star heat trace. -/
noncomputable section
open Manifold DifferentialGeometry Module.End MeasureTheory IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff InnerProductSpace

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The signed finite-fiber trace of the actual geometric heat kernel on its diagonal is
integrable against the original metric volume. -/
theorem integrable_twoFormHeatKernel_starTrace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap)
      (riemannianVolumeMeasure I M g) := by
  apply (integrable_twoFormStarHeatDensity g o ht).congr
  exact Filter.Eventually.of_forall fun x => (twoFormHeatKernel_starTrace_eq_tsum g o t ht x).symm

end IndexTheory.Analysis

namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The geometrically normalized heat density integrates to the intersection signature
of the same tangent-oriented integral fundamental class. -/
theorem integral_twoFormStarHeatDensity_eq_signature (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) {t : ℝ} (ht : 0 < t) :
    (∫ x, twoFormStarHeatDensity g o t x ∂riemannianVolumeMeasure I₄ M g) =
      (intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) : ℝ) := by
  have h := (hasSum_integral_starDensityTerm g o ht).tsum_eq.symm
  refine h.trans (Eq.trans (tsum_congr fun i => ?_)
    (hasSum_starHeat_native_eigenbasis g o ht).2.tsum_eq)
  exact (integral_densityTerm g o ht i).trans (real_inner_comm _ _)

/-- At every positive time the geometric kernel's diagonal trace with Hodge star inserted
integrates to the original signed integral intersection signature. -/
theorem integral_twoFormHeatKernel_starTrace_eq_signature (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) {t : ℝ} (ht : 0 < t) :
    (∫ x, LinearMap.trace ℝ (TangentSpace I₄ x [⋀^Fin 2]→L[ℝ] ℝ)
      ((metricHodgeStarTwoFormEndomorphism g o x).comp
        (twoFormHeatKernel g o t ht x x)).toLinearMap ∂riemannianVolumeMeasure I₄ M g) =
      (intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) : ℝ) := by
  exact (integral_congr_ae (Filter.Eventually.of_forall
    fun x => twoFormHeatKernel_starTrace_eq_tsum g o t ht x)).trans
      (integral_twoFormStarHeatDensity_eq_signature g o ht)

end Smoothability
