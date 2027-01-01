import Continuation.SignaturePointwiseMetric.Algebra
import Continuation.SignatureMixedCurvature.Evaluation
import Continuation.DiracParametricVolume.ChartDensityContinuity

/-! Original coordinate chart map and lowered tensor expression. -/
noncomputable section
open Bundle Set IsManifold ContinuousLinearMap
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology Bundle ContDiff BigOperators
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace Tensor.Tensor0SRiemannian
noncomputable def chartTrivializationLinearMapSymm (α : M) (b : M) : E →L[ℝ] E :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) b).toContinuousLinearMap.comp
    ((trivializationAt E (TangentSpace I) α).symmL ℝ b)

end Tensor.Tensor0SRiemannian
namespace Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorMetric
noncomputable def loweredCompose
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T : TensorRSModel r s ℝ E) : Tensor0SModel (r + s) ℝ E :=
  (lowerAllUpperIndices (I := I) (M := M) g r s b T).compContinuousLinearMap
    (fun _ : Fin (r + s) =>
      DifferentialGeometry.Tensor.Tensor0SRiemannian.chartTrivializationLinearMapSymm
        (I := I) (M := M) α b)

@[simp] lemma loweredCompose_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T : TensorRSModel r s ℝ E) (v : Fin (r + s) → E) :
    loweredCompose (I := I) (M := M) g r s α b T v =
      lowerAllUpperIndices (I := I) (M := M) g r s b T
        (fun i =>
          DifferentialGeometry.Tensor.Tensor0SRiemannian.chartTrivializationLinearMapSymm
            (I := I) (M := M) α b (v i)) := by
  unfold loweredCompose
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]

lemma loweredCompose_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T₁ T₂ : TensorRSModel r s ℝ E) :
    loweredCompose (I := I) (M := M) g r s α b (T₁ + T₂) =
      loweredCompose (I := I) (M := M) g r s α b T₁ +
        loweredCompose (I := I) (M := M) g r s α b T₂ := by
  unfold loweredCompose
  rw [ContinuousLinearMap.map_add]
  rfl

lemma loweredCompose_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (c : ℝ) (T : TensorRSModel r s ℝ E) :
    loweredCompose (I := I) (M := M) g r s α b (c • T) =
      c • loweredCompose (I := I) (M := M) g r s α b T := by
  unfold loweredCompose
  rw [ContinuousLinearMap.map_smul]
  rfl

lemma loweredCompose_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M) :
    loweredCompose (I := I) (M := M) g r s α b (0 : TensorRSModel r s ℝ E) =
      (0 : Tensor0SModel (r + s) ℝ E) := by
  unfold loweredCompose
  rw [ContinuousLinearMap.map_zero]
  rfl

end Tensor.TensorRSRiemannian
end DifferentialGeometry
