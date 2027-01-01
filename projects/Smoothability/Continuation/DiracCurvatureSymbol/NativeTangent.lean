import Smoothability.Topology.TangentMetricConnection
import Smoothability.Topology.SmoothIntrinsicFrameCoordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-! Original tangent curvature and its skew matrix in every actual quadratic metric frame. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

/-- The curvature of the original tangent metric connection is skew for that same metric. -/
theorem tangentMetricConnection_curvatureTensor_metric (x : M)
    (u v z w : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.metric.inner x (s.tangentMetricConnection.curvatureTensor x u v z) w =
      -s.metric.inner x z (s.tangentMetricConnection.curvatureTensor x u v w) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have hc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  exact hc.inner_curvatureTensor_eq_neg x u v z w

/-- Original tangent curvature has a skew real matrix in any original quadratic metric frame. -/
theorem tangentMetricConnection_curvatureMatrix_transpose (x : M)
    (u v : TangentSpace I x)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let A := LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x u v).comp e.toLinearMap))
    A.transpose = -A := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  ext i j
  change e.symm (s.tangentMetricConnection.curvatureTensor x u v (e (Pi.single i 1))) j =
    -e.symm (s.tangentMetricConnection.curvatureTensor x u v (e (Pi.single j 1))) i
  rw [bilin_positiveCliffordFrame_inverse_coordinate (s.metric.inner x).toBilinForm
      (s.metric.symm x) e,
    bilin_positiveCliffordFrame_inverse_coordinate (s.metric.inner x).toBilinForm
      (s.metric.symm x) e]
  change s.metric.inner x (e (Pi.single j 1))
      (s.tangentMetricConnection.curvatureTensor x u v (e (Pi.single i 1))) =
    -s.metric.inner x (e (Pi.single i 1))
      (s.tangentMetricConnection.curvatureTensor x u v (e (Pi.single j 1)))
  rw [s.metric.symm x (e (Pi.single j 1))]
  exact s.tangentMetricConnection_curvatureTensor_metric x u v
    (e (Pi.single i 1)) (e (Pi.single j 1))

end Smoothability.TangentSpinLift
