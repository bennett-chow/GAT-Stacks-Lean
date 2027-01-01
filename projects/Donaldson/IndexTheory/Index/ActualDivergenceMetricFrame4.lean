import IndexTheory.Index.SpinCLeviCivita4
import IndexTheory.Index.SpinManifoldDiracSquare4
import DifferentialGeometry.Geometry.Connection.LeviCivita.Divergence.FrameInvariance
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualDivergenceMetricFrame4
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor
open Spin4 DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The genuine pinned divergence is the Levi-Civita trace in any actual
metric coframe, without a coordinate or orthonormality surrogate premise. -/
theorem divergence_eq_metric_frame_trace
    (g : SmoothRiemannianMetric I M)
    (Z : ContMDiffSection I R4 ∞ (TangentSpace I : M → Type _))
    (x : M) (p : MetricTangentCoframe g x) :
    divergenceG g Z x =
      ∑ j : Fin 4, g.inner x
        (LeviCivita g Z.toFun x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)))
        ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) := by
  let b := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p
  have hinv : MetricInverseInBasis g x b (fun i j => if i=j then 1 else 0) := by
    intro i j
    have hb (r s : Fin 4) : g.inner x (b r) (b s) = if r=s then 1 else 0 :=
      metricCoframeBasis_inner (EuclideanSpace.basisFun (Fin 4) ℝ) g p r s
    constructor <;> simp [hb]
  rw [← metricTracePair0SAt_nablaCov_eq_divergence g Z x,
    metricTracePair0SAt_eq_sum_basis g b _ hinv]
  simp [nablaCovTensor_apply,DifferentialGeometry.Geometry.Curvature.vec2,b]
end IndexTheory.Index.ActualDivergenceMetricFrame4
#print axioms IndexTheory.Index.ActualDivergenceMetricFrame4.divergence_eq_metric_frame_trace
#lint- only unusedArguments simpNF synTaut
