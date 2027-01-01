import IndexTheory.Connection.LeviCivitaChart
import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Basic
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve

noncomputable section

open Bundle Manifold Module Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem metric_connectionEndomorphism_center
    (g : SmoothRiemannianMetric I M) (x : M) (X v : E) :
    connectionEndomorphismInChartL (LeviCivita g) x (extChartAt I x x) X v =
      chartChristoffelContraction g x X v (extChartAt I x x) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  rw [connectionEndomorphismInChartL_apply_of_mem _ _ (mem_extChartAt_target x),
    extChartAt_to_inv]
  change e.continuousLinearMapAt ℝ x
    ((LeviCivita g) (fun y => e.symmL ℝ y v) x (e.symmL ℝ x X)) = _
  rw [← CovariantDerivative.connectionForm_apply (LeviCivita g) e hx,
    connectionForm_leviCivita_apply g x (self_mem_chartLeviCivitaGoodSet x)]
  have hback : trivToE (I := I) x x (e.symmL ℝ x X) = X :=
    e.continuousLinearMapAt_symmL hx X
  rw [hback]

/-- The coordinate derivative of an actual tensor splits into its Levi–Civita
covariant derivative and the Christoffel action on its slots. -/
theorem tensor0SModelInChart_fderiv_leviCivita {n : ℕ}
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) (n := ∞) n)
    (x : M) (X : E) (v : Fin n → E) :
    fderiv ℝ (tensor0SModelInChart n x (fun y => T y)) (extChartAt I x x) X v =
      totalNabla0SFun n (LeviCivita g) T x
        (Fin.cons (tangentConstInChart x X x) (fun i => tangentConstInChart x (v i) x)) +
      ∑ i, tensor0SModelInChart n x (fun y => T y) (extChartAt I x x)
        (Function.update v i (chartChristoffelContraction g x X (v i) (extChartAt I x x))) := by
  have h := totalNabla0SFun_apply_tangentConstInChart n (LeviCivita g) T x X v
  rw [covariantDeriv_tensor0SModelAt_apply_slots, ModelWithCorners.range_eq_univ,
    fderivWithin_univ, ← tensor0SModelInChart_center_eq_tensor0SModelAt] at h
  have hsum : (∑ i, tensor0SModelInChart n x (fun y => T y) (extChartAt I x x)
      (Function.update v i
        (connectionEndomorphismInChartL (LeviCivita g) x (extChartAt I x x) X (v i)))) =
      ∑ i, tensor0SModelInChart n x (fun y => T y) (extChartAt I x x)
        (Function.update v i (chartChristoffelContraction g x X (v i) (extChartAt I x x))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun w => tensor0SModelInChart n x (fun y => T y)
      (extChartAt I x x) (Function.update v i w))
      (metric_connectionEndomorphism_center g x X (v i))
  rw [hsum] at h
  exact (eq_sub_iff_add_eq.mp h).symm

end IndexTheory
