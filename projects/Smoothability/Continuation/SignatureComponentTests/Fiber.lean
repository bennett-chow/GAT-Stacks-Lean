import Continuation.SignatureTensorMetrics.OrthonormalCoordinates
import Continuation.SignatureScalarProduct.LaplacianProduct

/-! Metric test tensors representing evaluation on any ordered tangent tuple. -/
noncomputable section
open Bundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- The tensor product of the metric dual covectors of an ordered family of vectors. -/
def metricEvaluationTest (g : SmoothRiemannianMetric I M) {x : M} {k : ℕ}
    (v : Fin k → TangentSpace I x) : Tensor0SSpace k I x :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compContinuousLinearMap
    (fun j => g.inner x (v j))

omit [FiniteDimensional ℝ E] in
theorem metricEvaluationTest_apply (g : SmoothRiemannianMetric I M) {x : M} {k : ℕ}
    (v w : Fin k → TangentSpace I x) :
    metricEvaluationTest g v w = ∏ j, g.inner x (v j) (w j) := by
  change (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)) (fun j => g.inner x (v j) (w j)) = _
  simp only [ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]

/-- The original metric pairing against this test reads exactly one evaluation of the tensor.
The formula includes the empty tuple and does not require the supplied vectors to form a frame. -/
theorem inner0S_metricEvaluationTest (g : SmoothRiemannianMetric I M) {x : M} {k : ℕ}
    (A : Tensor0SSpace k I x) (v : Fin k → TangentSpace I x) :
    inner0S g x k A (metricEvaluationTest g v) = A v := by
  classical
  let b := smoothOrthoFrameBasis g x
  have hb (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    simp only [b, smoothOrthoFrameBasis_apply, smoothOrthoFrame_orthonormal_at_center]
  have hc (w : TangentSpace I x) (i : Fin (Module.finrank ℝ E)) :
      b.repr w i = g.inner x w (b i) := by
    have he := congrArg (fun u => g.inner x (b i) u) (b.sum_repr w)
    simp only [map_sum, map_smul, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
    exact he.trans (g.symm x _ _)
  rw [inner0S_eq_sum_orthonormalBasis g x k b hb]
  let L := A.toMultilinearMap
  have hs := L.map_sum (fun j i => b.repr (v j) i • b i)
  simp only [b.sum_repr, MultilinearMap.map_smul_univ, smul_eq_mul] at hs
  rw [show A v = L v from rfl, hs]
  apply Finset.sum_congr rfl
  intro σ _
  rw [metricEvaluationTest_apply, mul_comm]
  simp only [hc]
  rfl

end DifferentialGeometry.Tensor0SBundle
