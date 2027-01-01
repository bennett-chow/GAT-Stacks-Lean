import Continuation.SignatureCurvatureTrace.HodgeCoordinates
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

/-- The ordered curvature-square signature contraction for the actual induced
Levi–Civita connection. The star is canonical for the same metric and orientation;
curvature is transported by the existing musical equivalence. -/
theorem sum_trace_hodgeStar_riemannOp_alternating_sq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    let A := fun i j : Fin 4 => (riemannOp (I := 𝓘(ℝ, Euclidean4))
      ((LeviCivita (I := 𝓘(ℝ, Euclidean4)) g).alternating 2) x (b i) (b j)).toLinearMap
    letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    let K := fun i j : Fin 4 => (exteriorPower.musicalEquiv 2).toLinearEquiv.symm.conj (A i j)
    (∑ i : Fin 4, ∑ j : Fin 4,
      LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x))
        (S.comp ((K i j).comp (K i j)))) =
      -8 * Matrix.trace (hodgeStarMatrix *
        (matrix (coefficients g x b) * matrix (coefficients g x b))) := by
  let A := fun i j : Fin 4 => (riemannOp (I := 𝓘(ℝ, Euclidean4))
    ((LeviCivita (I := 𝓘(ℝ, Euclidean4)) g).alternating 2) x (b i) (b j)).toLinearMap
  have hA (i j : Fin 4) := riemannOp_alternating_conj_coordinates g x b hON i j
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let m := (exteriorPower.musicalEquiv (E := TangentSpace 𝓘(ℝ, Euclidean4) x) 2).toLinearEquiv
  let e := m.trans (twoFormCoordinatesEquiv b)
  let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
    o.dimension_eq.symm).toLinearMap
  let K := fun i j : Fin 4 => m.symm.conj (A i j)
  have hS : e.conj S = hodgeStarMatrix.toLin' :=
    metric_hodgeStar_conj_coordinates g o x b hON hpos
  have hK (i j : Fin 4) : e.conj (K i j) =
      (curvatureTwoFormMatrix (coefficients g x b) i j).toLin' := by
    change (twoFormCoordinatesEquiv b).conj (m.conj (m.symm.conj _)) = _
    rw [LinearEquiv.conj_conj_symm]
    exact hA i j
  change (∑ i : Fin 4, ∑ j : Fin 4, LinearMap.trace ℝ _
    (S.comp ((K i j).comp (K i j)))) = _
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, Matrix.trace (hodgeStarMatrix *
        (curvatureTwoFormMatrix (coefficients g x b) i j *
          curvatureTwoFormMatrix (coefficients g x b) i j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← LinearMap.trace_conj' _ e, LinearEquiv.conj_comp,
        LinearEquiv.conj_comp, hS, hK,
        ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
    _ = _ := sum_trace_hodgeStarMatrix_curvatureTwoFormMatrix_sq _

end IndexTheory.MetricCurvature4
end
