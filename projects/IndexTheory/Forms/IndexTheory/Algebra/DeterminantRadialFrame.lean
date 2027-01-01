import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Determinants of radial frames under normalization -/
noncomputable section
open Module
namespace Module.Basis
variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] {n : ℕ}

/-- Adding multiples of the first vector to the remaining columns preserves a frame determinant. -/
theorem det_vecCons_add_smul (b : Basis (Fin (n+1)) 𝕜 E)
    (u : E) (v : Fin n → E) (c : Fin n → 𝕜) :
    b.det (Fin.cons u (fun i => v i + c i • u)) = b.det (Fin.cons u v) := by
  classical
  rw [Basis.det_apply, Basis.det_apply]
  conv_lhs => rw [← Matrix.det_transpose]
  conv_rhs => rw [← Matrix.det_transpose]
  apply Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 c) 0 rfl
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Fin.cons_zero, zero_mul, add_zero]
  · simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Fin.cons_succ, Fin.cons_zero,
      map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

/-- A common nonzero normalization scales the radial-frame determinant by its dimension;
 derivative terms parallel to the radius make no contribution. -/
theorem det_vecCons_smul_add (b : Basis (Fin (n+1)) 𝕜 E)
    (u : E) (v : Fin n → E) (r : 𝕜) (hr : r ≠ 0) (c : Fin n → 𝕜) :
    b.det (Fin.cons (r • u) (fun i => c i • u + r • v i)) =
      r ^ (n+1) * b.det (Fin.cons u v) := by
  have hv : (Fin.cons (r • u) (fun i => c i • u + r • v i)) =
      (fun i => r • ((Fin.cons (α := fun _ => E) u (fun j => v j + (c j / r) • u)) i)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [Fin.cons_succ, smul_add, smul_smul]
    have hc : r * (c j / r) = c j := by field_simp
    rw [hc]
    exact add_comm _ _
  rw [hv, b.det.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    det_vecCons_add_smul]

end Module.Basis
