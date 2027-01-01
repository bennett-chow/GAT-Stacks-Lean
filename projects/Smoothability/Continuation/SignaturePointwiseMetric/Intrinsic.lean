import Continuation.SignaturePointwiseMetric.Contraction

/-! Exact identification of the original coordinate metric with the original intrinsic metric. -/
noncomputable section
open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.TensorMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- The actual recursive coordinate metric on the actual model images of covariant tensors
equals their original intrinsic ordered tensor metric, with no factorial renormalization. -/
theorem covariantTensorInnerPointwise_toModel_eq_inner0S
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (S T : Tensor0SSpace s I x) :
    covariantTensorInnerPointwise s g x (Tensor0SSpace.toModel S) (Tensor0SSpace.toModel T) =
      inner0S g x s S T := by
  classical
  let b := (chartModelBasis E).map
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toLinearEquiv
  have hb (i : Fin (Module.finrank ℝ E)) : b i =
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (chartModelBasis E i) := rfl
  have hG (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (b i) (b j) = gramMatrixAt g x i j := rfl
  have hright : gramMatrixAt g x * (gramMatrixAt g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (gramMatrixAt_isUnit g x))
  let GI : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    (gramMatrixAt g x)⁻¹
  have hi : MetricInverseInBasis g x b GI := by
    intro i j
    constructor
    · simpa only [GI, hG, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (gramMatrixAt_inv_mul_self g x) i) j
    · simpa only [GI, hG, Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun hright i) j
  rw [inner0S_eq_coord g x s b _ hi, covariantTensorInnerPointwise_eq_sum]
  simp only [coordInner0S, tensor0SComponent, Tensor0SSpace.toModel_apply_model_vector, hb, GI]

/-- Conversely, the original model metric is the original intrinsic metric of the actual
inverse model images. This is equality of the given pairings, not a definition replacement. -/
theorem covariantTensorInnerPointwise_eq_inner0S_ofModel
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (S T : Tensor0SModel s ℝ E) :
    covariantTensorInnerPointwise s g x S T =
      inner0S g x s (Tensor0SSpace.ofModel S) (Tensor0SSpace.ofModel T) := by
  simpa only [Tensor0SSpace.toModel_ofModel] using
    covariantTensorInnerPointwise_toModel_eq_inner0S g x s
      (Tensor0SSpace.ofModel S) (Tensor0SSpace.ofModel T)

end DifferentialGeometry.TensorMetric
