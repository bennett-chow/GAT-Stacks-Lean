import Continuation.SignatureTensorFibers.All
import Continuation.SignatureMetricHodge.All

/-! Original tensor-fiber round trips and preservation of the native geometric tangent norm. -/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

section Tensor
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (r s : ℕ) (x : M)

example (T : Tensor0SSpace s I x) : Tensor0SSpace.ofModel (Tensor0SSpace.toModel T) = T :=
  Tensor0SSpace.ofModel_toModel T

example (T : ContinuousMultilinearMap 𝕜 (fun _ : Fin s => E) 𝕜) :
    Tensor0SSpace.toModel (Tensor0SSpace.ofModel (I := I) (x := x) T) = T :=
  Tensor0SSpace.toModel_ofModel T

example (T : TensorRSSpace r s I x) : TensorRSSpace.ofModel (TensorRSSpace.toModel T) = T :=
  TensorRSSpace.ofModel_toModel T

example (T : TensorRSModel r s 𝕜 E) :
    TensorRSSpace.toModel (TensorRSSpace.ofModel (I := I) (x := x) T) = T :=
  TensorRSSpace.toModel_ofModel T

example (T : Tensor0SSpace s I x) (v : Fin s → TangentSpace I x) :
    tensor0SSpaceFiberContinuousLinearEquiv s x T v = T v := rfl

example : Module.finrank 𝕜 (Tensor0SSpace 0 I x) = 1 := by
  rw [finrank_tensor0SSpace, pow_zero]

example : Module.finrank 𝕜 (TensorRSSpace r s I x) = (Module.finrank 𝕜 E) ^ (r + s) :=
  finrank_tensorRSSpace r s x
example : Isometry (tensor0SSpaceContinuousLinearEquiv (I := I) s x) :=
  tensor0SSpaceContinuousLinearEquiv_isometry s x

example : Isometry (tensorRSSpaceContinuousLinearEquiv (I := I) r s x) :=
  tensorRSSpaceContinuousLinearEquiv_isometry r s x
end Tensor

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (x : M)

example :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm

example :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ v : TangentSpace I x, ‖v‖ ^ 2 = g.inner x v v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change ∀ v : TangentSpace I x, ‖v‖ ^ 2 = g.inner x v v
  intro v
  exact (real_inner_self_eq_norm_sq v).symm
end Metric

section Zero
local notation "E₀" => EuclideanSpace ℝ (Fin 0)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₀ M] [IsManifold 𝓘(ℝ, E₀) 1 M]
  (x : M)

example : Module.finrank ℝ (Tensor0SSpace 0 𝓘(ℝ, E₀) x) = 1 := by
  rw [finrank_tensor0SSpace, pow_zero]

example : Module.finrank ℝ (Tensor0SSpace 1 𝓘(ℝ, E₀) x) = 0 := by
  rw [finrank_tensor0SSpace]
  simp

private local instance (y : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E₀) y) :=
  tangentSpaceNormedAddCommGroup y

private local instance (y : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E₀) y) :=
  tangentSpaceNormedSpace y

example : (Bundle.continuousMultilinearMap.curryFin0Equiv
    (𝕜 := ℝ) (F := E₀) (E := TangentSpace 𝓘(ℝ, E₀)) x).symm 3 Fin.elim0 = 3 :=
  Bundle.continuousMultilinearMap.curryFin0Equiv_symm_apply
    (𝕜 := ℝ) (F := E₀) (E := TangentSpace 𝓘(ℝ, E₀)) x 3 Fin.elim0
end Zero
