import Continuation.DiracCurvatureSymbol.NativeTangent
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

/-! Curvature symmetries and scalar trace for the original tangent metric. -/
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

/-- The original torsion-free tangent curvature satisfies the first Bianchi identity. -/
theorem tangentMetricConnection_curvatureTensor_cyclic (x : M)
    (u v w : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.tangentMetricConnection.curvatureTensor x u v w +
      s.tangentMetricConnection.curvatureTensor x v w u +
        s.tangentMetricConnection.curvatureTensor x w u v = 0 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  exact s.tangentMetricConnection.curvatureTensor_cyclic_eq_zero
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x u v w

/-- The original metric-lowered tangent curvature is invariant under pair interchange. -/
theorem tangentMetricConnection_curvatureTensor_swap_pairs (x : M)
    (u v w z : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.metric.inner x (s.tangentMetricConnection.curvatureTensor x u v w) z =
      s.metric.inner x (s.tangentMetricConnection.curvatureTensor x w z u) v := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have hc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  exact hc.inner_curvatureTensor_swap_pairs
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (I := I) (M := M)) x u v w z

/-- The scalar curvature of the original metric is its actual curvature contraction
in every original quadratic metric frame. -/
theorem metric_scalarCurvature_eq_frame_sum (x : M)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.metric.scalarCurvature x = ∑ i : Fin 4, ∑ j : Fin 4,
      s.metric.inner x
        (s.tangentMetricConnection.curvatureTensor x
          (e (Pi.single i 1)) (e (Pi.single j 1)) (e (Pi.single j 1)))
        (e (Pi.single i 1)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  let b : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
    (Pi.basisFun ℝ (Fin 4)).map e.toLinearEquiv
  have hb (i : Fin 4) : b i = e (Pi.single i 1) := by
    simp [b, Pi.basisFun_apply]
  have ho : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    change s.metric.inner x (b i) (b j) = _
    rw [hb, hb]
    change (s.metric.inner x).toBilinForm (e (Pi.single i 1)) (e (Pi.single j 1)) = _
    rw [bilin_positiveCliffordFrame_coordinate (s.metric.inner x).toBilinForm
      (s.metric.symm x) e]
    simp [Pi.single_apply]
  have hs := s.tangentMetricConnection.scalarCurvature_eq_sum_inner_curvatureTensor
    x (b.toOrthonormalBasis ho)
  change s.metric.scalarCurvature x = _ at hs
  rw [hs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Module.Basis.coe_toOrthonormalBasis, hb]
  exact s.metric.symm x _ _

end Smoothability.TangentSpinLift
