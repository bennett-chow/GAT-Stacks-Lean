import IndexTheory.SpinCIndex.Applications.TangentChartCoordinateOrientation
import IndexTheory.SpinCIndex.Applications.LocalHomologyLinearCoordinates
import IndexTheory.SpinCIndex.Applications.IntegralEuclideanModelSimplex

/-!
# Exact original tangent-chart normalization of the integral local class

The normalization is the original chart local-homology map followed by the
actual translation to zero. Its model value is the original coefficient-one
simplex transported through the standard Euclidean/Pi coordinate equivalence.
The sign uses the original tangent trivialization and standard ordered basis.
Integral primitivity is not asserted.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set Bundle
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.IntegralTangentChartNormalization
open IntegralParamOrientation LocalHomologyTransition IntegralEuclideanModelSimplex
open TangentChartCoordinateOrientation LocalHomologyLinearCoordinates
variable {m : ℕ}
variable {M : Type} [TopologicalSpace M] [T1Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ M]

open Classical in
theorem normalized_tangent_chart_class
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) M (m + 1))
    (p x : M) (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (m + 1))) p).source) :
    (normalizedLocalHomologyIso (m + 1) (chartAt (EuclideanSpace ℝ (Fin (m + 1))) p)
      x hx).hom.hom (orientedModelLocalClass o x) =
      if Orientation.map _
          ((trivializationAt (EuclideanSpace ℝ (Fin (m + 1)))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) p).continuousLinearEquivAt ℝ x
              (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
          (o.orientation x) = (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.orientation
      then integralEuclideanModelSimplex m else -integralEuclideanModelSimplex m := by
  let K := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)
  let A := (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  have h := normalized_chart_coordinate_class o K p x hx
  rw [normalizedLocalHomologyIso_linear_postcompose] at h
  have hoiff : Orientation.map _ (A.trans K).toLinearEquiv (o.orientation x) =
        (Pi.basisFun ℝ (Fin (m + 1))).orientation ↔
      Orientation.map _ A.toLinearEquiv (o.orientation x) =
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.orientation := by
    change Orientation.map _ (A.toLinearEquiv.trans K.toLinearEquiv) _ = _ ↔ _
    rw [DifferentialGeometry.orientation_map_trans, ← euclidean_model_orientation (m + 1)]
    exact (Orientation.map _ K.toLinearEquiv).injective.eq_iff
  apply (integralEuclideanModelIso m).toLinearEquiv.injective
  change (integralEuclideanModelIso m).hom.hom
      ((normalizedLocalHomologyIso (m + 1) (chartAt (EuclideanSpace ℝ (Fin (m + 1))) p)
        x hx).hom.hom (orientedModelLocalClass o x)) =
    (integralEuclideanModelIso m).hom.hom
      (if Orientation.map _ A.toLinearEquiv (o.orientation x) =
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.orientation
       then integralEuclideanModelSimplex m else -integralEuclideanModelSimplex m)
  change (integralEuclideanModelIso m).hom.hom
      ((normalizedLocalHomologyIso (m + 1) (chartAt (EuclideanSpace ℝ (Fin (m + 1))) p)
        x hx).hom.hom (orientedModelLocalClass o x)) =
      (if Orientation.map _ (A.trans K).toLinearEquiv (o.orientation x) =
          (Pi.basisFun ℝ (Fin (m + 1))).orientation
       then IntegralModelSimplex.integralModelSimplex m else -IntegralModelSimplex.integralModelSimplex m) at h
  split_ifs with ho
  · rw [integralEuclideanModelIso_modelSimplex]
    simpa only [ite_eq_left (hoiff.mpr ho)] using h
  · rw [map_neg, integralEuclideanModelIso_modelSimplex]
    simpa only [ite_eq_right (fun heq => ho (hoiff.mp heq))] using h

end IndexTheory.SpinCIndex.IntegralTangentChartNormalization
