import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.Hadamard
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Sharp determinant bounds from the norms of the individual coordinate covectors. -/

noncomputable section
open scoped InnerProductSpace
namespace LinearMap

/-- Hadamard's inequality in the coordinate rows of a possibly singular map
from a finite-dimensional real Hilbert space to a Euclidean space. -/
theorem normDet_le_pow_of_coordinate_bound {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin n) ℝ V)
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ i v, |A v i| ≤ K * ‖v‖) : A.normDet ≤ K ^ n := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have heq : A.adjoint.normDet = A.normDet := by
    rw [normDet_eq_norm_det_toMatrix _ e b, normDet_eq_norm_det_toMatrix _ b e,
      toMatrix_adjoint, Matrix.det_conjTranspose]
    simp
  let w (i) := A.adjoint (e i)
  have hw (i : Fin n) : ‖w i‖ ≤ K := by
    have he : ‖w i‖ ^ 2 = A (w i) i := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (A.adjoint (e i)) (w i) = A (w i) i
      rw [adjoint_inner_left]
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    have hbound := (le_abs_self (A (w i) i)).trans (hA i (w i))
    rw [← he] at hbound
    by_cases h : ‖w i‖ = 0
    · simpa [h] using hK
    · exact le_of_not_gt fun hlt => (not_le_of_gt (by
        nlinarith only [mul_pos (sub_pos.mpr hlt) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]))
        hbound
  have hd := (Matrix.posSemidef_gram ℝ w).det_le_prod_diag
  have hsq : A.adjoint.normDet ^ 2 = (Matrix.gram ℝ w).det := A.adjoint.normDet_sq_eq_det_gram e
  rw [← hsq, heq] at hd
  have hprod : (∏ i, (Matrix.gram ℝ w) i i) ≤ (K ^ n) ^ 2 := by
    calc
      _ = ∏ i, ‖w i‖ ^ 2 := by simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq]
      _ ≤ ∏ _ : Fin n, K ^ 2 := Finset.prod_le_prod₀ (fun i _ => sq_nonneg _)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hw i) 2)
      _ = _ := by simp [← pow_mul, Nat.mul_comm]
  exact (sq_le_sq₀ A.normDet_nonneg (pow_nonneg hK _)).mp (hd.trans hprod)

end LinearMap
