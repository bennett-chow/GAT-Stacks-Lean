import IndexTheory.SpinCIndex.Applications.IntegralLocalCoordinateOrientation
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Original tangent charts and their differential orientation sign

The coordinate differential is the original tangent-bundle trivialization,
followed by the specified linear model identification. Its local-homology
normalization uses the actual chart and translation maps.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set Bundle
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.TangentChartCoordinateOrientation
open IntegralLocalCoordinateOrientation IntegralParamOrientation LocalHomologyTransition IntegralModelSimplex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    {m : ℕ}

section Derivative
variable [IsManifold 𝓘(ℝ, E) 1 M]
omit [FiniteDimensional ℝ E] in
theorem hasMFDerivAt_chartAt_trivialization
    (p x : M) (hx : x ∈ (chartAt E p).source) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) x
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toContinuousLinearMap := by
  have hd := (mdifferentiableAt_atlas (I := 𝓘(ℝ, E)) (chart_mem_atlas E p) hx).hasMFDerivAt
  convert hd using 1
  rw [mfderiv_chartAt_eq_tangentCoordChange hx, Trivialization.coe_continuousLinearEquivAt_eq',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]

end Derivative

variable [IsManifold 𝓘(ℝ, E) ∞ M]
open Classical in
theorem normalized_chart_coordinate_class [T1Space M]
    (o : ManifoldOrientation 𝓘(ℝ, E) M (m + 1))
    (K : E ≃L[ℝ] (Fin (m + 1) → ℝ))
    (p x : M) (hx : x ∈ (chartAt E p).source) :
    (normalizedLocalHomologyIso (m + 1)
      ((chartAt E p).trans K.toHomeomorph.toOpenPartialHomeomorph) x
      ⟨hx, Set.mem_univ _⟩).hom.hom (orientedModelLocalClass o x) =
      if Orientation.map _
          (((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).trans K).toLinearEquiv
          (o.orientation x) = (Pi.basisFun ℝ (Fin (m + 1))).orientation
      then integralModelSimplex m else -integralModelSimplex m := by
  let B := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  apply normalizedLocalMap_orientedModelClass o
    ((chartAt E p).trans K.toHomeomorph.toOpenPartialHomeomorph) x
    ⟨hx, Set.mem_univ _⟩ (B.trans K)
  have h := K.hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_chartAt_trivialization (E := E) p x hx)
  exact h

end IndexTheory.SpinCIndex.TangentChartCoordinateOrientation
