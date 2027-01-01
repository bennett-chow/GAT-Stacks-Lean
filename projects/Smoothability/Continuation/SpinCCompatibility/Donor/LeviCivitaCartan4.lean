import Continuation.SpinCCompatibility.Donor.CartanFrame4
import Continuation.SpinCCompatibility.Donor.LeviCivitaProducer

/-! Literal donor metric Levi-Civita Cartan form. -/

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

/-- The actual Levi–Civita tangent coefficient, in the shared column `d+T`
convention and using the chosen metric on the original tangent fibers. -/
def leviCivitaCartanForm (x : M) : TangentSpace I x →L[ℝ]
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact @cartanFrameConnection (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q x

/-- Evaluation is the actual Levi–Civita derivative of the frame vector. -/
theorem leviCivitaCartanForm_apply {x : M}
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) x)
    (X : TangentSpace I x) (u : EuclideanSpace ℝ (Fin 4)) :
    leviCivitaCartanForm g q x X u = (q x).toContinuousLinearEquiv g
      (LeviCivita g (fun y => ((q y).toContinuousLinearEquiv g).symm u) x X) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact @cartanFrameConnection_apply (EuclideanSpace ℝ (Fin 4)) _ _ H _ I M _ _
    (EuclideanSpace ℝ (Fin 4)) _ _ _ (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
    (metricTangentInnerProductSpace g) _ _ _ (LeviCivita g) q x hq X u


end Metric
end
end IndexTheory.Index.Spin4
