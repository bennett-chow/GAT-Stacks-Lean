import IndexTheory.Donaldson.RealLattice
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.Linter

/-! Transport definiteness of the actual integral lattice to its actual real
tensor scalar extension. The existing rational-density Gram theorem supplies
real positivity; no positivity of the real extension is assumed. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.IntegralRealTensorDefinite
open Module Matrix TensorProduct
open scoped TensorProduct BigOperators
open IndexTheory.Donaldson
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℤ V]
  (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)

theorem baseChange_matrix :
    LinearMap.BilinForm.toMatrix (b.baseChange ℝ) (B.baseChange ℝ) =
      (LinearMap.BilinForm.toMatrix b B).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, Basis.baseChange_apply,
    LinearMap.BilinForm.baseChange_tmul, mul_one, zsmul_eq_mul, Matrix.map_apply]

include b in
theorem baseChange_posDef (hS : B.IsSymm) (hP : PositiveDefinite B) :
    (B.baseChange ℝ).toQuadraticMap.PosDef := by
  intro x hx
  change 0 < B.baseChange ℝ x x
  rw [(B.baseChange ℝ).apply_eq_dotProduct_toMatrix_mulVec (b.baseChange ℝ),
    baseChange_matrix]
  have hc : (fun i => (b.baseChange ℝ).repr x i) ≠ 0 := by
    intro h
    apply hx
    apply (b.baseChange ℝ).repr.injective
    ext i
    exact congrFun h i
  simpa using (integralForm_realMatrix_posDef b B hS hP).dotProduct_mulVec_pos hc

theorem baseChange_neg :
    (-B).baseChange ℝ = -(B.baseChange ℝ) := by
  ext x y
  change (-B).baseChange ℝ (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) =
    -(B.baseChange ℝ (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y))
  simp only [LinearMap.BilinForm.baseChange_tmul, LinearMap.neg_apply,
    neg_smul]

include b in
theorem baseChange_negative (hS : B.IsSymm) (hP : PositiveDefinite (-B)) :
    (-(B.baseChange ℝ).toQuadraticMap).PosDef := by
  have hs : (-B).IsSymm := hS.neg
  have h := baseChange_posDef b (-B) hs hP
  rw [baseChange_neg,LinearMap.BilinMap.toQuadraticMap_neg] at h
  exact h

end IndexTheory.Index.IntegralRealTensorDefinite
#lint- only unusedArguments simpNF checkType synTaut
