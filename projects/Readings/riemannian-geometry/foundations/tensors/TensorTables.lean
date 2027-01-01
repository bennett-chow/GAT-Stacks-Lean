import DifferentialGeometry.Tensor.RSTensor.Coordinates.BasisEvaluation
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-!
# Tensors at a point

Companion to Foundations of Riemannian Geometry.
The upper indices are tested on covectors, the lower indices on vectors.
Our mixed pairing takes the vector first. The last section uses the tensor
model and the tensor fiber in Ziyang Qin's DifferentialGeometry.
-/

noncomputable section

open Module LinearMap
open scoped Matrix Manifold

namespace TensorTables

section TwoArguments

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (b : Basis ι ℝ V)

theorem product_value (α β : Dual ℝ V) (v w : V) :
    α.smulRight β v w = α v * β w := rfl

theorem product_columns (α β : Dual ℝ V) (u v w z : V) :
    (α.smulRight β u w) * (α.smulRight β v z) -
      (α.smulRight β u z) * (α.smulRight β v w) = 0 := by
  simp only [product_value]
  ring

theorem quarter_turn (x y : ℝ) (unit : x ^ 2 + y ^ 2 = 1) :
    x * x - (-y) * y = 1 := by
  rw [← unit]
  ring

theorem reconstruct (B : LinearMap.BilinForm ℝ V) (v w : V) :
    B v w = ∑ i, ∑ j, b.repr v i * B (b i) (b j) * b.repr w j := by
  have h := Matrix.toBilin_apply b (LinearMap.BilinForm.toMatrix b B) v w
  simpa only [Matrix.toBilin_toMatrix, LinearMap.BilinForm.toMatrix_apply] using h

theorem unique_from_table (A : Matrix ι ι ℝ) :
    ∃! B : LinearMap.BilinForm ℝ V, ∀ i j, B (b i) (b j) = A i j := by
  obtain ⟨B, hB⟩ := (LinearMap.BilinForm.toMatrix b).surjective A
  refine ⟨B, fun i j => ?_, fun C hC => ?_⟩
  · rw [← LinearMap.BilinForm.toMatrix_apply, hB]
  · apply (LinearMap.BilinForm.toMatrix b).injective
    rw [hB]
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hC]

theorem new_basis (c : Basis κ ℝ V) (B : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm.toMatrix c B = (b.toMatrix c)ᵀ * LinearMap.BilinForm.toMatrix b B * b.toMatrix c :=
  (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B).symm

theorem two_inputs (c : Basis κ ℝ W) (B : LinearMap.BilinForm ℝ V) (L : W →ₗ[ℝ] V) :
    LinearMap.BilinForm.toMatrix c (B.comp L L) =
      (LinearMap.toMatrix c b L)ᵀ * LinearMap.BilinForm.toMatrix b B * LinearMap.toMatrix c b L :=
  LinearMap.BilinForm.toMatrix_comp b c B L L

theorem symmetric_recovery (B : LinearMap.BilinForm ℝ V) (h : ∀ v w, B v w = B w v) (v w : V) :
    B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
  simp only [map_add, LinearMap.add_apply, h w v]
  ring

theorem shear_pairing (t a b c d : ℝ) :
    (a + t * b) * (c + t * d) + b * d =
      a * c + t * (a * d + b * c) + (1 + t ^ 2) * b * d := by
  ring

theorem fixed_arrows (t : ℝ) :
    (1 - t) * (2 + t) + t * ((1 - t) * (-1) + 1 * (2 + t)) +
      (1 + t ^ 2) * 1 * (-1) = 1 := by
  ring

end TwoArguments

section Mixed

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem vector_from_readings (φ : Dual ℝ (Dual ℝ V)) :
    ∃! v : V, ∀ α : Dual ℝ V, α v = φ α := by
  refine ⟨(evalEquiv ℝ V).symm φ, fun α => apply_evalEquiv_symm_apply ℝ V α φ, ?_⟩
  intro w hw
  apply (evalEquiv ℝ V).injective
  rw [LinearEquiv.apply_symm_apply]
  ext α
  exact hw α

theorem mixed_operator (T : V →ₗ[ℝ] Dual ℝ (Dual ℝ V)) :
    ∃! A : V →ₗ[ℝ] V, ∀ (v : V) (α : Dual ℝ V), α (A v) = T v α := by
  let A := (evalEquiv ℝ V).symm.toLinearMap.comp T
  have h : ∀ (v : V) (α : Dual ℝ V), α (A v) = T v α :=
    fun v α => apply_evalEquiv_symm_apply ℝ V α (T v)
  refine ⟨A, h, ?_⟩
  intro B hB
  ext v
  exact (vector_from_readings (T v)).unique (hB v) (h v)

end Mixed

section Contraction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem operator_column (b : Basis ι ℝ V) (A : V →ₗ[ℝ] V) (v : V) :
    ∑ i, b.dualBasis i (A v) • b i = A v := by
  simp only [Basis.dualBasis_apply, Basis.sum_repr]

theorem diagonal_sum (b : Basis ι ℝ V) (A : V →ₗ[ℝ] V) :
    ∑ i, b.dualBasis i (A (b i)) = LinearMap.trace ℝ V A := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b A]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Basis.dualBasis_apply]

theorem projection_trace (t : ℝ) :
    ((1 - t) * 1 + (-t) * (-1) = 1) ∧
    ((1 - t) * t + (-t) * (1 - t) = 0) ∧
    ((1 - t) + t = 1) := by
  constructor
  · ring
  constructor <;> ring

end Contraction

section TensorComponents

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem all_tables (r s : ℕ)
    (a : (Fin r → Fin (finrank ℝ E)) × (Fin s → Fin (finrank ℝ E)) → ℝ) :
    ∃! T : TensorRSModel r s ℝ E, ∀ ij, evalAtBasisCLETensorRSModel (E := E) r s T ij = a ij := by
  let e := evalAtBasisCLETensorRSModel (E := E) r s
  refine ⟨e.symm a, fun ij => congrFun (e.apply_symm_apply a) ij, ?_⟩
  intro T hT
  apply e.injective
  rw [e.apply_symm_apply]
  exact funext hT

theorem model_dimension (r s : ℕ) :
    finrank ℝ (TensorRSModel r s ℝ E) = finrank ℝ E ^ (r + s) :=
  finrank_tensorRSModel r s

theorem fiber_dimension {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (r s : ℕ) (p : M) :
    finrank ℝ (TensorRSSpace r s I p) = finrank ℝ E ^ (r + s) :=
  finrank_tensorRSSpace r s p

end TensorComponents

end TensorTables
