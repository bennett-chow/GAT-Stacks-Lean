import IndexTheory.Geometry.TwoFormPotentialWeyl4
import IndexTheory.Geometry.SignatureCurvatureTraces4

/-! # Signature traces of the actual two-form curvature potential

The heat-sign endomorphism is the negative of the geometric curvature potential
in the differential Weitzenböck identity. Its coordinate matrix is the existing
negative Weitzenböck matrix, so the finite signature contractions apply to the
actual metric operator.
-/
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

/-- The actual heat-sign potential has the negative Weitzenböck matrix in
any orthonormal tangent basis. -/
theorem negative_twoFormCurvaturePotential_conj_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    (twoFormCoordinatesEquiv b).conj (-(metricTwoFormCurvaturePotential g x).toLinearMap) =
      (negativeWeitzenbockMatrix (coefficients g x b)).toLin' := by
  apply LinearMap.ext
  intro a
  change (twoFormCoordinatesEquiv b)
    (-(metricTwoFormCurvaturePotential g x ((twoFormCoordinatesEquiv b).symm a))) = _
  rw [map_neg, metricTwoFormCurvaturePotential_eq_scalar_sub_weyl]
  change -((twoFormCoordinatesEquiv b)
    ((metricScalarAt g x / 3) • ((twoFormCoordinatesEquiv b).symm a) -
      (2 : ℝ) • metricWeylOperator4 g x ((twoFormCoordinatesEquiv b).symm a))) = _
  rw [map_sub, map_smul, map_smul, LinearEquiv.apply_symm_apply]
  change -((metricScalarAt g x / 3) • a -
    (2 : ℝ) • twoFormCoordinates
      (metricWeylOperator4 g x ((twoFormCoordinatesEquiv b).symm a)) b) = _
  rw [metricWeylOperator4_coordinates g x b hON]
  change -((metricScalarAt g x / 3) • a -
    (2 : ℝ) • (weylMatrix (coefficients g x b) *ᵥ
      ((twoFormCoordinatesEquiv b) ((twoFormCoordinatesEquiv b).symm a)))) =
    negativeWeitzenbockMatrix (coefficients g x b) *ᵥ a
  rw [LinearEquiv.apply_symm_apply, negativeWeitzenbockMatrix_eq_weyl,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    scalar_eq_coordinates g x b hON]
  abel

/-- The linear heat-potential contribution to the inserted Hodge trace vanishes
for the actual metric curvature endomorphism. -/
theorem trace_hodgeStar_negative_twoFormCurvaturePotential
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
    let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    let P := (exteriorPower.musicalEquiv 2).toLinearEquiv.symm.conj A
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x)) (S.comp P) = 0 := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
  have hA := negative_twoFormCurvaturePotential_conj_coordinates g x b hON
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let m := (exteriorPower.musicalEquiv (E := TangentSpace 𝓘(ℝ, Euclidean4) x) 2).toLinearEquiv
  let e := m.trans (twoFormCoordinatesEquiv b)
  let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
    o.dimension_eq.symm).toLinearMap
  let P := m.symm.conj A
  have hS : e.conj S = hodgeStarMatrix.toLin' :=
    metric_hodgeStar_conj_coordinates g o x b hON hpos
  have hP : e.conj P = (negativeWeitzenbockMatrix (coefficients g x b)).toLin' := by
    change (twoFormCoordinatesEquiv b).conj (m.conj (m.symm.conj _)) = _
    rw [LinearEquiv.conj_conj_symm]
    exact hA
  change LinearMap.trace ℝ _ (S.comp P) = 0
  rw [← LinearMap.trace_conj' _ e, LinearEquiv.conj_comp, hS, hP,
    ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    trace_hodgeStarMatrix_negativeWeitzenbockMatrix]

open scoped Matrix.Norms.Frobenius in
/-- The quadratic heat-potential contribution is four times the difference of
the Hilbert–Schmidt squared Weyl-block norms, in a positive orthonormal basis. -/
theorem trace_hodgeStar_negative_twoFormCurvaturePotential_sq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
    let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    let P := (exteriorPower.musicalEquiv 2).toLinearEquiv.symm.conj A
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x))
        (S.comp (P.comp P)) =
      4 * (‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) := by
  let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
  have hA := negative_twoFormCurvaturePotential_conj_coordinates g x b hON
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  let m := (exteriorPower.musicalEquiv (E := TangentSpace 𝓘(ℝ, Euclidean4) x) 2).toLinearEquiv
  let e := m.trans (twoFormCoordinatesEquiv b)
  let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
    o.dimension_eq.symm).toLinearMap
  let P := m.symm.conj A
  have hS : e.conj S = hodgeStarMatrix.toLin' :=
    metric_hodgeStar_conj_coordinates g o x b hON hpos
  have hP : e.conj P = (negativeWeitzenbockMatrix (coefficients g x b)).toLin' := by
    change (twoFormCoordinatesEquiv b).conj (m.conj (m.symm.conj _)) = _
    rw [LinearEquiv.conj_conj_symm]
    exact hA
  change LinearMap.trace ℝ _ (S.comp (P.comp P)) = _
  rw [← LinearMap.trace_conj' _ e, LinearEquiv.conj_comp, LinearEquiv.conj_comp,
    hS, hP, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    trace_hodgeStarMatrix_negativeWeitzenbockMatrix_sq,
    trace_hodgeStar_matrix_sq_eq_weyl_norm]

open scoped Matrix.Norms.Frobenius in
/-- The ordered-pair curvature-square contribution for the actual induced
Levi–Civita connection is minus eight times the Weyl-block norm difference. -/
theorem sum_trace_hodgeStar_riemannOp_alternating_sq_eq_weyl_norm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    let A := fun i j : Fin 4 => (riemannOp (I := 𝓘(ℝ, Euclidean4))
      ((LeviCivita (I := 𝓘(ℝ, Euclidean4)) g).alternating 2) x (b i) (b j)).toLinearMap
    let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    let K := fun i j : Fin 4 => (exteriorPower.musicalEquiv 2).toLinearEquiv.symm.conj (A i j)
    (∑ i : Fin 4, ∑ j : Fin 4,
      LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x))
        (S.comp ((K i j).comp (K i j)))) =
      -8 * (‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) := by
  simpa only [trace_hodgeStar_matrix_sq_eq_weyl_norm] using
    sum_trace_hodgeStar_riemannOp_alternating_sq g o x b hON hpos

end IndexTheory.MetricCurvature4
