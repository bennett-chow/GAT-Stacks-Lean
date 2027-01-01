import IndexTheory.Index.SpinManifoldDiracSquare4
import IndexTheory.Index.SpinCLeviCivita4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualMetricCartanCoefficients4
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Connection
open Spin4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]

/-- The actual column-frame connection coefficients in a fixed tangent chart. -/
def chartConnectionCoefficients
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (z : R4) (i j k : Fin 4) : ℝ :=
  realEndMatrix (chartMetricTangentConnection4 g q a z
    (chartMetricDirections4 g q a z i)) k j

/-- Genuine Levi-Civita zero torsion supplies the actual chart Lie bracket. -/
theorem actual_chart_frame_bracket
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (z : R4) (hz : z ∈ (extChartAt I a).target)
    (hq : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      ((extChartAt I a).symm z)) (i j : Fin 4) :
    VectorField.lieBracket ℝ
      (fun y => chartMetricDirections4 g q a y i)
      (fun y => chartMetricDirections4 g q a y j) z =
      ∑ k : Fin 4,
        (chartConnectionCoefficients g q a z i j k - chartConnectionCoefficients g q a z j i k) •
          chartMetricDirections4 g q a z k := by
  have h := chartMetric_CartanTorsionFreeAt g q a hz hq i j
  change _ - _ = _
  rw [h]
  unfold frameTangentDerivative chartConnectionCoefficients
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact (sub_smul _ _ _).symm

/-- Metric compatibility supplies actual skewness of the chart coefficients. -/
theorem actual_chart_coefficients_skew
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (z : R4) (hz : z ∈ (extChartAt I a).target)
    (hq : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      ((extChartAt I a).symm z)) (i j k : Fin 4) :
    chartConnectionCoefficients g q a z i j k = -chartConnectionCoefficients g q a z i k j := by
  apply realEndMatrix_skew
  apply metricParametrizedCartanFrameConnection_mem_skewAdjoint
  intro u
  exact (hq u).comp z ((contMDiffOn_extChartAt_symm (I := I) (n := 1) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz))

omit [T2Space M] [BoundarylessManifold I M] in
/-- Chart coefficients equal the actual manifold Levi-Civita coefficients;
this identity fixes the connection used in both sides of the Stokes bridge. -/
theorem actual_chart_coefficients_eq_leviCivita
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    (a : M) (z : R4) (hz : z ∈ (extChartAt I a).target)
    (hq : ∀ u : R4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y,((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      ((extChartAt I a).symm z)) (i j k : Fin 4) :
    chartConnectionCoefficients g q a z i j k =
      (leviCivitaCartanForm g q ((extChartAt I a).symm z)
        (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1)) k := by
  unfold chartConnectionCoefficients realEndMatrix chartMetricTangentConnection4 chartMetricDirections4
  rw [metricChartFrame_connection_apply g q a hz hq,
    leviCivitaCartanForm_apply g q hq]
end IndexTheory.Index.ActualMetricCartanCoefficients4
#print axioms IndexTheory.Index.ActualMetricCartanCoefficients4.actual_chart_coefficients_eq_leviCivita
#lint- only unusedArguments simpNF synTaut
