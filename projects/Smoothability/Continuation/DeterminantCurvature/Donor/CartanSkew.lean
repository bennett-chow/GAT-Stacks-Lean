import Continuation.SpinCCompatibility.Donor.LeviCivitaCartan4
import Continuation.DeterminantCurvature.Donor.MetricTangentSmoothness
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Continuation.DeterminantCurvature.Adapter.CartanMetric
import Continuation.DeterminantCurvature.Donor.LeviCivitaMetricCompatibility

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

/-- The chosen metric gives actual skew-adjoint Levi–Civita coefficients. -/
theorem leviCivitaCartanForm_skew {x : M}
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) :
    leviCivitaCartanForm g q x X ∈ skewAdjoint.submodule ℝ _ := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact @cartanFrameConnection_mem_skewAdjoint (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ _ (LeviCivita g)
    (metricTangent_LeviCivita_isMetricCompatible g) q x hq X

end Metric
end
end IndexTheory.Index.Spin4
