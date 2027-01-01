import Continuation.SignatureTensorFields.TensorOperations
import Continuation.SignatureCurvatureOperator.AlgebraicTensor
import Mathlib.Tactic.FinCases

/-! # Smooth Kulkarni–Nomizu products of covariant two-tensors -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private def knSlotsFirst : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def knSlotsSecond : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def knSlotsThird : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def knSlotsFourth : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The smooth Kulkarni–Nomizu product. Its definition needs no symmetry
hypothesis; for symmetric inputs it is an algebraic curvature tensor. -/
def kulkarniNomizuField
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) 2) :
    Tensor0SField (I := I) (M := M) (n := ∞) 4 :=
  Tensor0SField.domDomCongr ∞ knSlotsFirst (tensor0SFieldProduct ∞ A B) +
  Tensor0SField.domDomCongr ∞ knSlotsSecond (tensor0SFieldProduct ∞ A B) -
  Tensor0SField.domDomCongr ∞ knSlotsThird (tensor0SFieldProduct ∞ A B) -
  Tensor0SField.domDomCongr ∞ knSlotsFourth (tensor0SFieldProduct ∞ A B)

private theorem permutedProduct_apply
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (e : Equiv.Perm (Fin 4)) (x : M) (v : Fin 4 → TangentSpace I x) :
    Tensor0SField.domDomCongr ∞ e (tensor0SFieldProduct ∞ A B) x v =
      A x ![v (e 0), v (e 1)] * B x ![v (e 2), v (e 3)] := by
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1 <;> congr 1 <;> funext k <;> fin_cases k <;> rfl

/-- The four-term contraction convention, with no hidden factor two. -/
theorem kulkarniNomizuField_apply
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (x : M) (v : Fin 4 → TangentSpace I x) :
    kulkarniNomizuField A B x v =
      A x ![v 0, v 2] * B x ![v 1, v 3] +
      A x ![v 1, v 3] * B x ![v 0, v 2] -
      A x ![v 0, v 3] * B x ![v 1, v 2] -
      A x ![v 1, v 2] * B x ![v 0, v 3] := by
  change ((Tensor0SField.domDomCongr ∞ knSlotsFirst (tensor0SFieldProduct ∞ A B)) x v +
    (Tensor0SField.domDomCongr ∞ knSlotsSecond (tensor0SFieldProduct ∞ A B)) x v -
    (Tensor0SField.domDomCongr ∞ knSlotsThird (tensor0SFieldProduct ∞ A B)) x v -
    (Tensor0SField.domDomCongr ∞ knSlotsFourth (tensor0SFieldProduct ∞ A B)) x v) = _
  simp only [permutedProduct_apply, knSlotsFirst, knSlotsSecond, knSlotsThird, knSlotsFourth]
  rfl

theorem kulkarniNomizuField_comm
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) 2) :
    kulkarniNomizuField A B = kulkarniNomizuField B A := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  change kulkarniNomizuField A B x v = kulkarniNomizuField B A x v
  rw [kulkarniNomizuField_apply, kulkarniNomizuField_apply]
  ring

/-- Symmetric two-tensors produce an algebraic curvature tensor in every
finite dimension; symmetry is required only at the evaluated point. -/
theorem kulkarniNomizuField_mem_algebraicCurvatureTensorSubmodule
    (A B : Tensor0SField (I := I) (M := M) (n := ∞) 2) (x : M)
    (hA : ∀ u v : TangentSpace I x, A x ![u, v] = A x ![v, u])
    (hB : ∀ u v : TangentSpace I x, B x ![u, v] = B x ![v, u]) :
    kulkarniNomizuField A B x ∈ algebraicCurvatureTensorSubmodule (I := I) x := by
  rw [mem_algebraicCurvatureTensorSubmodule_iff_symmetries]
  refine ⟨?_, ?_, ?_⟩
  · intro u v w z
    simp only [tensor04StandardAt, kulkarniNomizuField_apply, vec4]
    norm_num
    ring
  · intro u v w z
    simp only [tensor04StandardAt, kulkarniNomizuField_apply, vec4]
    norm_num
    ring
  · intro u v w z
    simp only [tensor04StandardAt, kulkarniNomizuField_apply, vec4]
    norm_num
    rw [hA w v, hA w u, hA v u, hB w v, hB w u, hB v u]
    ring

end IndexTheory
