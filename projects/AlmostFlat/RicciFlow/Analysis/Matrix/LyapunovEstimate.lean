/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.Lyapunov
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
/-! # Frobenius estimates for the Lyapunov operator

The named Frobenius norm can be used alongside the matrix operator norm without
changing local norm instances. Orthogonal invariance is proved from the trace
formula. A positive lower bound on `P` yields
`2 * μ * frobeniusNorm X ≤ frobeniusNorm (P * X + X * P)` by diagonalizing `P`
at a single point. No smooth choice of eigenbasis is needed.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The Frobenius norm named explicitly, so it can coexist with the matrix operator norm. -/
noncomputable def frobeniusNorm (A : Matrix n n ℝ) : ℝ := ‖A‖
/-- The square of the Frobenius norm is the sum of squared entries. -/
theorem frobeniusNorm_sq (A : Matrix n n ℝ) : frobeniusNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [frobeniusNorm, frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · positivity
/-- The Frobenius square is the trace of the Gram matrix. -/
theorem frobeniusNorm_sq_eq_trace (A : Matrix n n ℝ) :
    frobeniusNorm A ^ 2 = (Aᵀ * A).trace := by
  rw [frobeniusNorm_sq]
  simp only [trace, diag_apply, mul_apply, transpose_apply, sq]
  exact Finset.sum_comm
/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg (A : Matrix n n ℝ) : 0 ≤ frobeniusNorm A := norm_nonneg A

/-- Left orthogonal multiplication preserves the Frobenius norm. -/
theorem frobeniusNorm_orthogonal_mul {U : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) (A : Matrix n n ℝ) : frobeniusNorm (U * A) = frobeniusNorm A := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [frobeniusNorm_sq_eq_trace, frobeniusNorm_sq_eq_trace, transpose_mul]
  simp only [mul_assoc, ← mul_assoc Uᵀ U, hU, one_mul]

/-- Right orthogonal multiplication preserves the Frobenius norm. -/
theorem frobeniusNorm_mul_orthogonal {U : Matrix n n ℝ}
    (hU : U * Uᵀ = 1) (A : Matrix n n ℝ) : frobeniusNorm (A * U) = frobeniusNorm A := by
  apply (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [frobeniusNorm_sq_eq_trace, frobeniusNorm_sq_eq_trace, transpose_mul]
  rw [mul_assoc, trace_mul_comm]
  simp only [mul_assoc, hU, mul_one]

/-- A lower eigenvalue bound controls the inverse Lyapunov operator in Frobenius norm. -/
theorem PosDef.frobeniusNorm_lyapunov_lower_bound_eigenvalues {P : Matrix n n ℝ}
    (hP : P.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (hbound : ∀ i, μ ≤ hP.isHermitian.eigenvalues i) (X : Matrix n n ℝ) :
    (2 * μ) * frobeniusNorm X ≤ frobeniusNorm (lyapunov P X) := by
  let u := hP.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star u)
  have hdiag : e P = diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) :=
    hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have henorm (B : Matrix n n ℝ) : frobeniusNorm (e B) = frobeniusNorm B := by
    change frobeniusNorm ((star (u : Matrix n n ℝ)) * B * (u : Matrix n n ℝ)) = _
    have hU : (u : Matrix n n ℝ) * (u : Matrix n n ℝ)ᵀ = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self u
    rw [frobeniusNorm_mul_orthogonal hU]
    apply frobeniusNorm_orthogonal_mul
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose] using hU
  have heq : e (lyapunov P X) =
      lyapunov (diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues)) (e X) := by
    simp only [lyapunov_apply, map_add, map_mul, hdiag]
  rw [← henorm X, ← henorm (lyapunov P X), heq]
  apply (sq_le_sq₀ (mul_nonneg (by positivity) (frobeniusNorm_nonneg _))
    (frobeniusNorm_nonneg _)).mp
  rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  simp only [lyapunov_apply, add_apply, diagonal_mul, mul_diagonal, Function.comp_apply]
  change (2 * μ) ^ 2 * e X i j ^ 2 ≤
    (hP.isHermitian.eigenvalues i * e X i j + e X i j * hP.isHermitian.eigenvalues j) ^ 2
  have hb : 2 * μ ≤ hP.isHermitian.eigenvalues i + hP.isHermitian.eigenvalues j := by
    linarith [hbound i, hbound j]
  have hb' : (2 * μ)^2 ≤ (hP.isHermitian.eigenvalues i + hP.isHermitian.eigenvalues j)^2 :=
    (sq_le_sq₀ (by positivity) (le_trans (by positivity) hb)).mpr hb
  nlinarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg (e X i j))]
/-- Transpose preserves the explicitly named Frobenius norm. -/
theorem frobeniusNorm_transpose (A : Matrix n n ℝ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := frobenius_norm_transpose A

/-- The triangle inequality for a difference, with the norm unambiguous. -/
theorem frobeniusNorm_sub_le (A B : Matrix n n ℝ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := norm_sub_le A B

/-- A quadratic-form lower bound controls the inverse Lyapunov operator in Frobenius norm. -/
theorem PosDef.frobeniusNorm_lyapunov_lower_bound {P : Matrix n n ℝ} (hP : P.PosDef)
    {μ : ℝ} (hμ : 0 < μ) (hbound : μ • (1 : Matrix n n ℝ) ≤ P) (X : Matrix n n ℝ) :
    (2 * μ) * frobeniusNorm X ≤ frobeniusNorm (lyapunov P X) := by
  apply hP.frobeniusNorm_lyapunov_lower_bound_eigenvalues hμ _ X
  intro i
  let u := hP.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star u)
  have hdiag : e P = diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) :=
    hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hpsd : (e (P - μ • (1 : Matrix n n ℝ))).PosSemidef :=
    (le_iff.mp hbound).conjTranspose_mul_mul_same (u : Matrix n n ℝ)
  have heq : e (P - μ • (1 : Matrix n n ℝ)) =
      diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) - μ • (1 : Matrix n n ℝ) := by
    simp only [map_sub, map_smul, map_one, hdiag]
  rw [heq] at hpsd
  have hi := hpsd.diag_nonneg (i := i)
  simpa only [sub_apply, diagonal_apply_eq, smul_apply, one_apply_eq, smul_eq_mul,
    mul_one, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, sub_nonneg] using hi

end Matrix
