import IndexTheory.Index.ActualExteriorChart4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualMetricExteriorChart4
open Bundle DifferentialGeometry DifferentialForm Filter Set
open Spin4 ActualExteriorChart4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

variable [I.Boundaryless] [T2Space M]
omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
/-- Actual chart metric directions transport back to the original tangent
frame in every point of the fixed source. -/
theorem chartMetricDirection_symmL
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a x : M) (hx : x ∈ (extChartAt I a).source) (j : Fin 4) :
    (trivializationAt R4 (TangentSpace I) a).symmL ℝ x
      (chartMetricDirections4 g q a (extChartAt I a x) j) =
      ((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1) := by
  have hb : x ∈ (trivializationAt R4 (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx
  unfold chartMetricDirections4 metricChartFrame
  rw [(extChartAt I a).left_inv hx]
  exact (trivializationAt R4 (TangentSpace I) a).symmL_continuousLinearMapAt hb _

omit [BoundarylessManifold I M] [T2Space M] in
/-- Actual smooth metric frame directions meet the derivative premise of
Cartan's formula. No differentiability assumption is retained separately. -/
theorem differentiable_chartMetricDirection
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a x : M) (hx : x ∈ (extChartAt I a).source)
    (hq : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    (j : Fin 4) :
    DifferentiableAt ℝ (fun z => chartMetricDirections4 g q a z j) (extChartAt I a x) := by
  apply (contDiffAt_metricChartFrame_apply (n := 1) g q a ((extChartAt I a).map_source hx)
    (EuclideanSpace.single j 1) ?_).differentiableAt (by norm_num)
  rw [(extChartAt I a).left_inv hx]
  exact (hq (EuclideanSpace.single j 1)).of_le (by norm_num)

omit [T2Space M] in
/-- The genuine exterior derivative in a fixed actual metric moving frame.
All six bracket corrections remain in the formula. -/
theorem exteriorDerivative_three_metric_frame
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (γ : DifferentialForm I M 3) (x : M)
    (hx : x ∈ (extChartAt I a).source)
    (hq : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x) :
    exteriorDerivative γ x
      (fun j => ((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) =
      (∑ i : Fin 4, (-1 : ℝ)^i.val *
        fderiv ℝ (fun z => coordinateForm a γ z
          (i.removeNth (chartMetricDirections4 g q a z)))
          (extChartAt I a x) (chartMetricDirections4 g q a (extChartAt I a x) i)) -
      ∑ i : Fin 3, ∑ j ≥ i, (-1 : ℝ)^(i.val+j.val) *
        coordinateForm a γ (extChartAt I a x)
          (Matrix.vecCons
            (VectorField.lieBracket ℝ
              (fun z => chartMetricDirections4 g q a z i.castSucc)
              (fun z => chartMetricDirections4 g q a z j.succ) (extChartAt I a x))
            (j.removeNth (i.castSucc.removeNth (chartMetricDirections4 g q a (extChartAt I a x))))) := by
  have h := exteriorDerivative_three_chart_moving a γ x hx
    (fun j z => chartMetricDirections4 g q a z j)
    (differentiable_chartMetricDirection g q a x hx hq)
  simpa only [chartMetricDirection_symmL g q a x hx] using h
end IndexTheory.Index.ActualMetricExteriorChart4
#print axioms IndexTheory.Index.ActualMetricExteriorChart4.exteriorDerivative_three_metric_frame
#lint- only unusedArguments simpNF synTaut
