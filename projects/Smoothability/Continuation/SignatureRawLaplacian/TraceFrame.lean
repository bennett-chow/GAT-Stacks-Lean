import Continuation.SignatureRoughLaplacian.All
import Continuation.SignatureMetricHodge.MetricTopology
import Continuation.DiracRawConnection.RawBundleConnectionLaplacian

/-! The actual raw Laplacian frame computes the original metric tensor trace, even in rank zero. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private def frameBasis (g : SmoothRiemannianMetric I M) (x : M) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := by
  letI : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  letI : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  classical
  have hon : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ E) =>
      smoothOrthoFrame g x i x) := by
    rw [orthonormal_iff_ite]
    intro i j
    let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  exact (OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge).toBasis

private theorem frameBasis_apply (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) : frameBasis g x i = smoothOrthoFrame g x i x := by
  simp only [frameBasis, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_mk]

/-- The original smooth orthonormal frame computes the intrinsic metric trace.
The empty sum in dimension zero is included. -/
theorem metricTraceFirstTwo0SAt_eq_sum_smoothOrthoFrame
    (g : SmoothRiemannianMetric I M) {s : ℕ} {x : M}
    (T : Tensor0SSpace (s + 2) I x) (tail : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0SAt g T tail =
      ∑ i : Fin (Module.finrank ℝ E),
        T (Fin.cons (smoothOrthoFrame g x i x)
          (Fin.cons (smoothOrthoFrame g x i x) tail)) := by
  have hb : ∀ i j, g.inner x (frameBasis g x i) (frameBasis g x j) =
      if i = j then 1 else 0 := by
    intro i j
    let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    rw [frameBasis_apply, frameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g x i j
  have h := metricTraceFirstTwo0STensor_apply_orthonormal g x T (frameBasis g x) hb tail
  simpa only [frameBasis_apply, metricTraceFirstTwo0STensor_apply] using h

end DifferentialGeometry.Geometry.Operator
