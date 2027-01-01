/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Exact projection coefficients for a bilinear Gram matrix

The ambient bilinear form can be degenerate. Only its matrix on the chosen
finite family is required to be invertible. This applies to Dirichlet pairings
without incorrectly making the whole function space an inner product space.
-/

set_option autoImplicit false
noncomputable section
open LinearMap
open scoped BigOperators Matrix

namespace LinearMap.BilinForm

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [Fintype ι]

/-- Pairing a finite-combination residual is exactly its Gram-matrix residual. -/
theorem apply_sub_sum_eq_gram_residual (B : LinearMap.BilinForm 𝕜 V) (u : ι → V)
    (h : V) (c : ι → 𝕜) (i : ι) :
    B (u i) (h - ∑ j, c j • u j) =
      B (u i) h - (toMatrixAux u B *ᵥ c) i := by
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
    toMatrixAux_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

variable [DecidableEq ι]

/-- Inverting the Gram matrix on the actual pairing gives an exactly orthogonal
residual. No orthonormality on a different pairing is used. -/
theorem apply_sub_sum_inverse_gram_eq_zero (B : LinearMap.BilinForm 𝕜 V) (u : ι → V)
    (h : V) (hG : IsUnit (toMatrixAux u B).det) (i : ι) :
    B (u i) (h - ∑ j,
      ((toMatrixAux u B)⁻¹ *ᵥ (fun k => B (u k) h)) j • u j) = 0 := by
  rw [apply_sub_sum_eq_gram_residual, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec, sub_self]

/-- Exact orthogonality characterizes the inverse-Gram coefficients uniquely. -/
theorem residual_orthogonal_iff_eq_inverse_gram (B : LinearMap.BilinForm 𝕜 V) (u : ι → V)
    (h : V) (hG : IsUnit (toMatrixAux u B).det) (c : ι → 𝕜) :
    (∀ i, B (u i) (h - ∑ j, c j • u j) = 0) ↔
      c = (toMatrixAux u B)⁻¹ *ᵥ (fun k => B (u k) h) := by
  constructor
  · intro hc
    have he : toMatrixAux u B *ᵥ c = (fun k => B (u k) h) := by
      funext i
      have hh := hc i
      rw [apply_sub_sum_eq_gram_residual] at hh
      exact (sub_eq_zero.mp hh).symm
    calc
      c = (toMatrixAux u B)⁻¹ *ᵥ (toMatrixAux u B *ᵥ c) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
      _ = _ := congrArg (fun v => (toMatrixAux u B)⁻¹ *ᵥ v) he
  · rintro rfl i
    exact apply_sub_sum_inverse_gram_eq_zero B u h hG i

end LinearMap.BilinForm
