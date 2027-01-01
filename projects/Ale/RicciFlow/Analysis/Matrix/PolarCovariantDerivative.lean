/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PolarDerivative

/-! # Infinitesimal orthogonal equivariance of polar correction

The Sylvester identity and its proved uniqueness imply that skew-adjoint
changes of the target frame commute with the actual polar differential. This
makes the sharp Frobenius bound apply to covariant rather than raw coordinate
variations, without choosing a local frame with zero connection coefficients.
-/

open scoped Matrix.Norms.L2Operator MatrixOrder
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Infinitesimal left orthogonal equivariance of the actual polar differential. -/
theorem fderiv_polarFactor_skew_mul {A : Matrix n n ℝ} (hA : IsUnit A)
    {K : Matrix n n ℝ} (hK : Kᵀ = -K) :
    fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A (K * A) =
      K * polarFactor A := by
  let U := polarFactor A
  let P := CFC.sqrt (Aᴴ * A)
  let V := fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A (K * A)
  have hgram : (Aᴴ * A).PosDef :=
    PosDef.conjTranspose_mul_self A (mulVec_injective_of_isUnit hA)
  have hP : P.PosDef := isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt _ hgram.isStrictlyPositive)
  have hPt : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hfac : U * P = A := polarFactor_mul_sqrt hA
  have hUU : U * Uᵀ = 1 :=
    (mem_orthogonalGroup_iff n ℝ).mp (polarFactor_mem_orthogonalGroup hA)
  have he : Uᵀ * V = Uᵀ * (K * U) := by
    apply hP.lyapunov_bijective.injective
    have hd := lyapunov_fderiv_polarFactor hA (K * A)
    change lyapunov P (Uᵀ * V) = Uᵀ * (K * A) - (K * A)ᵀ * U at hd
    rw [hd, lyapunov_apply, ← hfac]
    simp only [transpose_mul, hPt, hK, mul_neg, neg_mul, sub_neg_eq_add, mul_assoc,
      add_comm]
  have hh := congrArg (fun B : Matrix n n ℝ => U * B) he
  simpa only [← mul_assoc, hUU, one_mul] using hh

/-- Adding a skew connection coefficient before polar differentiation adds the
same coefficient acting on the output orthogonal factor. -/
theorem fderiv_polarFactor_add_skew_mul {A : Matrix n n ℝ} (hA : IsUnit A)
    {K : Matrix n n ℝ} (hK : Kᵀ = -K) (B : Matrix n n ℝ) :
    fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A (B + K * A) =
      fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A B + K * polarFactor A := by
  rw [map_add, fderiv_polarFactor_skew_mul hA hK]

/-- The sharp polar differential estimate holds for the covariant variations
in arbitrary orthonormal coordinates; their skew connection coefficient cancels. -/
theorem frobeniusNorm_fderiv_polarFactor_add_skew_mul_le
    {A : Matrix n n ℝ} (hA : IsUnit A) {K : Matrix n n ℝ} (hK : Kᵀ = -K)
    {μ : ℝ} (hμ : 0 < μ) (hbound : μ • (1 : Matrix n n ℝ) ≤ CFC.sqrt (Aᴴ * A))
    (B : Matrix n n ℝ) :
    frobeniusNorm (fderiv ℝ (polarFactor : Matrix n n ℝ → Matrix n n ℝ) A B +
      K * polarFactor A) ≤ μ⁻¹ * frobeniusNorm (B + K * A) := by
  rw [← fderiv_polarFactor_add_skew_mul hA hK]
  exact frobeniusNorm_fderiv_polarFactor_le hA hμ hbound _

end Matrix
