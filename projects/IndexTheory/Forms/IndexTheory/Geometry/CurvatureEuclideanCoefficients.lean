import IndexTheory.Geometry.MetricCoefficientDecay
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

/-! # Actual covariant curvature coefficients on a Euclidean open set

This converts the coordinate (1,3) curvature supplied by the metric two-jet
into the actual (0,4) tensor appearing in the Chern angular form. The metric
used to lower the last index is the same metric as in the curvature producer.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Exact lowering of the actual coordinate curvature in the inherited
Euclidean chart, with the repository's curvature index order retained. -/
theorem metricRm04At_onOpen_eq_sum_chartRiemannTensor
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (x : U) (a b c d : Fin (finrank ℝ E)) :
    metricRm04At g x
      (vec4 (chartModelBasis E a) (chartModelBasis E b)
        (chartModelBasis E c) (chartModelBasis E d)) =
      ∑ l, chartRiemannTensor g x c a b l (x : E) *
        metricCoefficientsOnOpen U g x (chartModelBasis E d) (chartModelBasis E l) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B := centeredChartTangentBasis (I := 𝓘(ℝ,E)) x
  have hB (i : Fin (finrank ℝ E)) : B i = chartModelBasis E i := by
    rw [show B i = chartBasisVecFiber (I := 𝓘(ℝ,E)) x i x from
      (chartBasisVecFiber_self x i).symm]
    simp only [chartBasisVecFiber,symmL_opens_model]
    rfl
  have hR : chartRiemannCLM g x (B a) (B b) (B c) =
      ∑ l, chartRiemannTensor g x c a b l (x : E) • B l := by
    rw [chartRiemannCLM_apply]
    simp only [B,Module.Basis.repr_self_apply,ite_mul,mul_ite,mul_one,mul_zero,
      one_mul,zero_mul,ite_smul,zero_smul,Finset.sum_ite_irrel,
      Finset.sum_const_zero,Fintype.sum_ite_eq,extChartAt_opens_apply]
  have h := metricRm04StandardAt_eq_chartRiemannCLM g x (B a) (B b) (B c) (B d)
  rw [metricRm04StandardAt_apply,hR,map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  simp only [metricCoefficientsOnOpen_apply]
  simp only [hB] at h
  convert h using 1

end IndexTheory
