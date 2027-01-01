import Continuation.DiracCurvatureContraction.NativeRiemann
import Continuation.DiracTangentTrace.SkewTrace

/-! Pair interchange and trace contraction for the original tangent curvature. -/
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

/-- Each entry of the original tangent curvature matrix is its metric component
in the same actual quadratic metric frame. -/
theorem tangentMetricConnection_curvatureMatrix_apply (x : M)
    (u v : TangentSpace I x)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) (i j : Fin 4) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x u v).comp e.toLinearMap)) i j =
      s.metric.inner x (s.tangentMetricConnection.curvatureTensor x u v
        (e (Pi.single j 1))) (e (Pi.single i 1)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  change e.symm (s.tangentMetricConnection.curvatureTensor x u v (e (Pi.single j 1))) i = _
  rw [bilin_positiveCliffordFrame_inverse_coordinate (s.metric.inner x).toBilinForm
    (s.metric.symm x) e]
  exact s.metric.symm x _ _

/-- The original tangent curvature components interchange the argument pair and
matrix-index pair in every actual quadratic metric frame. -/
theorem tangentMetricConnection_curvatureMatrix_swap_pairs (x : M)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) (r t i j : Fin 4) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let A := fun a b : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x
        (e (Pi.single a 1)) (e (Pi.single b 1))).comp e.toLinearMap))
    A r t i j = A i j r t := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  rw [s.tangentMetricConnection_curvatureMatrix_apply,
    s.tangentMetricConnection_curvatureMatrix_apply,
    s.tangentMetricConnection_curvatureTensor_swap_pairs,
    s.tangentMetricConnection.curvatureTensor_antisymm x (e (Pi.single j 1))]
  simp only [LinearMap.neg_apply, map_neg, neg_apply]
  rw [s.tangentMetricConnection_curvatureTensor_metric, neg_neg]
  exact s.metric.symm x _ _

/-- Contracting the two original tangent-curvature component matrices is the
negative trace of their product, with both argument pairs in the same actual frame. -/
theorem tangentMetricConnection_curvatureMatrix_contraction (x : M)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) (i j k l : Fin 4) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let A := fun a b : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x
        (e (Pi.single a 1)) (e (Pi.single b 1))).comp e.toLinearMap))
    ∑ r : Fin 4, ∑ t : Fin 4, A r t i j * A r t k l = -Matrix.trace (A i j * A k l) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  simp_rw [s.tangentMetricConnection_curvatureMatrix_swap_pairs x e _ _ i j,
    s.tangentMetricConnection_curvatureMatrix_swap_pairs x e _ _ k l]
  exact Matrix.sum_mul_eq_neg_trace_mul_of_transpose_eq_neg _ _
    (s.tangentMetricConnection_curvatureMatrix_transpose x
      (e (Pi.single k 1)) (e (Pi.single l 1)) e)

end Smoothability.TangentSpinLift
