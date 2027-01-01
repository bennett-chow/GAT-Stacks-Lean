import Continuation.SignatureTensorFields.TensorOperations

/-! Exact compatibility of original smooth tensor operations with their fiber maps. -/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Tensor0SBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (n : WithTop ℕ∞) [IsManifold I 1 M] [IsManifold I (n + 1) M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace 𝕜 (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- The original smooth product evaluates to the original tensor-fiber product. -/
theorem tensor0SFieldProduct_apply {s q : ℕ}
    (A : Tensor0SField (I := I) (M := M) n s)
    (B : Tensor0SField (I := I) (M := M) n q) (x : M) :
    tensor0SFieldProduct n A B x = Tensor0SSpace.product (A x) (B x) := by
  apply tensor0SSpace_ext (s + q) x
  intro v
  exact (Bundle.continuousMultilinearMap.product_fun_apply
    (F := E) (E := TangentSpace I) (A x) (B x) v).trans
      (Tensor0SSpace.product_apply (A x) (B x) v).symm

/-- Undoing a slot permutation recovers the same original smooth tensor field. -/
@[simp] theorem Tensor0SField.domDomCongr_symm_apply {s s' : ℕ} (e : Fin s ≃ Fin s')
    (A : Tensor0SField (I := I) (M := M) n s) :
    Tensor0SField.domDomCongr n e.symm (Tensor0SField.domDomCongr n e A) = A := by
  simpa using Tensor0SField.domDomCongr_trans n e e.symm A

/-- The reverse composite also recovers the original smooth tensor field. -/
@[simp] theorem Tensor0SField.domDomCongr_apply_symm {s s' : ℕ} (e : Fin s ≃ Fin s')
    (A : Tensor0SField (I := I) (M := M) n s') :
    Tensor0SField.domDomCongr n e (Tensor0SField.domDomCongr n e.symm A) = A := by
  simpa using Tensor0SField.domDomCongr_trans n e.symm e A

end DifferentialGeometry.Tensor0SBundle
