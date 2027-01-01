import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Tensor.Alternating.Wedge

/-!
# Curvature two-forms of a Riemannian metric

These are actual continuous alternating maps on a tangent space, obtained
by fixing the frame slots of the canonical Levi–Civita curvature tensor.
-/

namespace IndexTheory

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private def curvaturePairMap (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ :=
  (((tensor0SSpaceFiberContinuousLinearEquiv 4 x) (metricRm04At g x)).curryLeft v).curryLeft u

omit [T2Space M] in
private theorem curvaturePairMap_apply (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) (w : Fin 2 → TangentSpace I x) :
    curvaturePairMap g x u v w = metricRm04At g x (vec4 v u (w 0) (w 1)) := by
  change metricRm04At g x (Fin.cons v (Fin.cons u w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `Ω(u,v)(X,Y) = ⟨R(X,Y)v,u⟩`, with the metric connection fixed. -/
def curvatureTwoFormAt (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap := curvaturePairMap g x u v
  map_eq_zero_of_eq' w i j hij hne := by
    have hw : w 0 = w 1 := by
      fin_cases i <;> fin_cases j
      · exact False.elim (hne rfl)
      · exact hij
      · exact hij.symm
      · exact False.elim (hne rfl)
    change curvaturePairMap g x u v w = 0
    rw [curvaturePairMap_apply, hw]
    have h := rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
      (metricCurvatureSections g).rm04Realizes v u (w 1) (w 1)
    simp only [metricRm04_apply] at h
    linarith

theorem curvatureTwoFormAt_apply (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) (w : Fin 2 → TangentSpace I x) :
    curvatureTwoFormAt g x u v w =
      metricRm04At g x (vec4 (w 0) (w 1) v u) := by
  change curvaturePairMap g x u v w = _
  rw [curvaturePairMap_apply]
  simpa only [metricRm04_apply] using
    rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g)
      (metricCurvatureSections g).rm04Realizes v u (w 0) (w 1)

theorem curvatureTwoFormAt_skew (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) : curvatureTwoFormAt g x u v = -curvatureTwoFormAt g x v u := by
  ext w
  rw [ContinuousAlternatingMap.neg_apply, curvatureTwoFormAt_apply, curvatureTwoFormAt_apply]
  simpa only [metricRm04_apply] using
    rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
      (metricCurvatureSections g).rm04Realizes (w 0) (w 1) v u

end
end IndexTheory
