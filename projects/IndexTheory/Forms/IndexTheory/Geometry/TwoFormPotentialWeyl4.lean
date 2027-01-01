import IndexTheory.Geometry.TwoFormCurvaturePotential
import IndexTheory.Geometry.MetricWeylCurvature4
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology

/-! # The geometric two-form curvature potential in dimension four -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators Matrix
namespace IndexTheory
open CurvatureCoordinates4 MetricCurvature4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private theorem potentialTensor_weyl
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    metricTwoFormCurvaturePotentialTensor g x v =
      -2 * metricWeylTensor4 g x v - metricScalarAt g x / 6 *
        kulkarniNomizuField (metricTensorField g) (metricTensorField g) x v := by
  change -2 * metricRm04 g x v -
    kulkarniNomizuField (metricRicci g) (metricTensorField g) x v =
    -2 * (metricRm04 g x v + (1 / 2 : ℝ) *
      kulkarniNomizuField (metricRicci g) (metricTensorField g) x v -
      (1 / 12 : ℝ) * (metricScalarAt g x *
        kulkarniNomizuField (metricTensorField g) (metricTensorField g) x v)) - _
  ring

private theorem potential_apply_pair
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) (p : Fin 6) :
    metricTwoFormCurvaturePotential g x α ![b (pairLeft p), b (pairRight p)] =
      metricScalarAt g x / 3 * α ![b (pairLeft p), b (pairRight p)] -
        2 * metricWeylOperator4 g x α ![b (pairLeft p), b (pairRight p)] := by
  change curvatureOperatorEndomorphismAt g x
      ⟨metricTwoFormCurvaturePotentialTensor g x,
        metricTwoFormCurvaturePotentialTensor_mem g x⟩ α _ =
    metricScalarAt g x / 3 * α _ - 2 * curvatureOperatorEndomorphismAt g x
      ⟨metricWeylTensor4 g x, metricWeylTensor4_mem_algebraicCurvatureTensorSubmodule g x⟩ α _
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x b hON,
    curvatureOperatorEndomorphismAt_apply_orthonormal g x b hON]
  simp_rw [potentialTensor_weyl, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hgg :
      (∑ i : Fin 4, ∑ j : Fin 4,
        kulkarniNomizuField (metricTensorField g) (metricTensorField g) x
          ![b i, b j, b (pairLeft p), b (pairRight p)] * α ![b i, b j]) =
      4 * α ![b (pairLeft p), b (pairRight p)] := by
    simp only [kulkarniNomizuField_apply, metricTensorField_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hON]
    simp_rw [← twoFormValue_twoFormCoordinates α b]
    fin_cases p <;> simp [Fin.sum_univ_succ, pairLeft, pairRight, twoFormValue] <;> ring
  rw [hgg]
  ring

/-- In dimension four the actual symmetric curvature potential is scalar/3
times identity minus twice the actual Weyl endomorphism. This identifies the
zero-order tensor; the differential Weitzenbock identity is separate. -/
theorem metricTwoFormCurvaturePotential_eq_scalar_sub_weyl
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    metricTwoFormCurvaturePotential g x =
      (metricScalarAt g x / 3) • ContinuousLinearMap.id ℝ _ -
        (2 : ℝ) • metricWeylOperator4 g x := by
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) = 4 := by
    change Module.finrank ℝ Euclidean4 = 4
    simp [Euclidean4]
  let b := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)).reindex (finCongr hd)
  have hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  apply ContinuousLinearMap.ext
  intro α
  apply (twoFormCoordinatesEquiv b.toBasis).injective
  funext p
  exact potential_apply_pair g x b.toBasis hON α p

end IndexTheory
