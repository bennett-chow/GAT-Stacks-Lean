import Continuation.SignatureOrientationDerivative.Transition
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! The chart derivative is the original tangent-bundle coordinate equivalence. -/
noncomputable section
open DifferentialGeometry Manifold Bundle
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.TangentChartCoordinateOrientation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

section Derivative
variable [IsManifold 𝓘(ℝ, E) 1 M]
theorem hasMFDerivAt_chartAt_trivialization
    (p x : M) (hx : x ∈ (chartAt E p).source) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) x
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toContinuousLinearMap
      := by
  have hd := (mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) (chart_mem_atlas E p) hx).hasMFDerivAt
  convert hd using 1
  rw [mfderiv_chartAt_eq_tangentCoordChange hx, Trivialization.coe_continuousLinearEquivAt_eq',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]

end Derivative
end IndexTheory.SpinCIndex.TangentChartCoordinateOrientation
