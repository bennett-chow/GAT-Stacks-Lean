import Continuation.SignatureCurvatureTrace.CurvatureCoordinates
import Continuation.SignatureMetricHodge.All

/-! # Hodge traces of the actual induced connection curvature -/
noncomputable section
open scoped Manifold ContDiff BigOperators Matrix
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace IndexTheory.MetricCurvature4
open CurvatureCoordinates4
private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

/-- Coordinate conjugation intertwines the actual induced curvature and its
negative slot-action matrix. -/
theorem riemannOp_alternating_conj_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Fin 4) :
    (twoFormCoordinatesEquiv b).conj
      (riemannOp (I := 𝓘(ℝ, Euclidean4)) ((LeviCivita g).alternating 2) x (b i) (b j)).toLinearMap =
        (curvatureTwoFormMatrix (coefficients g x b) i j).toLin' := by
  apply LinearMap.ext
  intro a
  change twoFormCoordinates
      (riemannOp (I := 𝓘(ℝ, Euclidean4)) ((LeviCivita g).alternating 2) x (b i) (b j)
        ((twoFormCoordinatesEquiv b).symm a)) b = _
  rw [riemannOp_alternating_coordinates g x b hON]
  change curvatureTwoFormMatrix (coefficients g x b) i j *ᵥ
    ((twoFormCoordinatesEquiv b) ((twoFormCoordinatesEquiv b).symm a)) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

omit [T2Space M] in
/-- Canonical metric star has the positive-frame matrix under the existing
musical and two-form coordinate equivalences. -/
theorem metric_hodgeStar_conj_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let e := (exteriorPower.musicalEquiv 2).toLinearEquiv.trans (twoFormCoordinatesEquiv b)
    e.conj (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap = hodgeStarMatrix.toLin' := by
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let e := (exteriorPower.musicalEquiv 2).toLinearEquiv.trans (twoFormCoordinatesEquiv b)
  apply LinearMap.ext
  intro a
  change twoFormCoordinates (exteriorPower.musicalEquiv 2
    (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm (e.symm a))) b = _
  rw [metric_hodgeStar_twoFormCoordinates g o x b hON hpos]
  change ![(e (e.symm a)) 5, -(e (e.symm a)) 4, (e (e.symm a)) 3,
    (e (e.symm a)) 2, -(e (e.symm a)) 1, (e (e.symm a)) 0] = _
  rw [LinearEquiv.apply_symm_apply]
  exact (hodgeStarMatrix_mulVec a).symm

end IndexTheory.MetricCurvature4
end
