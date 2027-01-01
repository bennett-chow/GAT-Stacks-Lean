import Continuation.SpinCCompatibility.Donor.LeviCivitaCartan4
import Continuation.DeterminantCurvature.Adapter.CartanDerivative

/-! Selected donor assembly slice with receiving support proofs.
Exact original sources and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology


section Metric
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (q : ∀ x : M, MetricTangentCoframe g x)

/-- In actual metric coframe coordinates, Levi–Civita is `d+T`. -/
theorem leviCivitaCartanForm_covariantDerivative {x : M}
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    {s : ∀ y, TangentSpace I y}
    (hs : MDifferentiableAt I I.tangent (fun y => (⟨y, s y⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    (q x).toContinuousLinearEquiv g (LeviCivita g s x X) =
      mvfderiv I (fun y => (q y).toContinuousLinearEquiv g (s y)) x X +
        leviCivitaCartanForm g q x X ((q x).toContinuousLinearEquiv g (s x)) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact @cartanFrame_covariantDerivative (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q x hq s hs X

end Metric
end
end IndexTheory.Index.Spin4
