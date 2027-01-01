/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PolarDecomposition
import RicciFlow.Analysis.Matrix.LyapunovEstimate

/-! # The orthogonal Procrustes problem and its energy gap

The polar factor of an invertible real square matrix is its nearest orthogonal
matrix in Frobenius norm. A positive lower singular-value bound gives an explicit
quadratic gap in the trace maximization problem. These statements apply to the
full orthogonal group, including both determinant components.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius in
private theorem frobeniusNorm_sub_rev (A B : Matrix n n ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := norm_sub_rev A B

/-- Expansion of the squared Frobenius distance using the trace inner product. -/
theorem frobeniusNorm_sub_sq (A B : Matrix n n ℝ) :
    frobeniusNorm (A - B) ^ 2 = frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 -
      2 * (Aᵀ * B).trace := by
  have ht : (Bᵀ * A).trace = (Aᵀ * B).trace := by
    rw [← trace_transpose (Bᵀ * A), transpose_mul, transpose_transpose]
  simp only [frobeniusNorm_sq_eq_trace, transpose_sub, sub_mul, mul_sub,
    trace_sub, ht]
  ring

private theorem trace_conj_mul_lower_bound {P : Matrix n n ℝ} {μ : ℝ}
    (hP : μ • (1 : Matrix n n ℝ) ≤ P)
    (X : Matrix n n ℝ) : μ * frobeniusNorm X ^ 2 ≤ (Xᵀ * P * X).trace := by
  have hp := ((le_iff.mp hP).conjTranspose_mul_mul_same X).trace_nonneg
  simp only [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, trace_sub, trace_smul, smul_eq_mul,
    ← frobeniusNorm_sq_eq_trace] at hp
  exact sub_nonneg.mp hp

private theorem trace_orthogonal_gap {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Q * Qᵀ = 1) :
    P.trace - (Qᵀ * P).trace = (1 / 2 : ℝ) * ((Q - 1)ᵀ * P * (Q - 1)).trace := by
  have hq : (Qᵀ * P * Q).trace = P.trace := by
    rw [trace_mul_cycle, hQ, one_mul]
  have ht : (P * Q).trace = (Qᵀ * P).trace := by
    rw [← trace_transpose (P * Q), transpose_mul, hP]
  simp only [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one,
    trace_sub, hq, ht]
  ring

/-- A lower singular-value bound yields a quadratic gap for polar trace maximization. -/
theorem polarFactor_trace_gap {A Z : Matrix n n ℝ} (hA : IsUnit A)
    (hZ : Z ∈ orthogonalGroup n ℝ) {μ : ℝ}
    (hbound : μ • (1 : Matrix n n ℝ) ≤ CFC.sqrt (Aᴴ * A)) :
    (μ / 2) * frobeniusNorm (Z - polarFactor A)^2 ≤
      ((polarFactor A)ᵀ * A).trace - (Zᵀ * A).trace := by
  let U := polarFactor A
  let P := CFC.sqrt (Aᴴ * A)
  let Q := Uᵀ * Z
  have hU := polarFactor_mem_orthogonalGroup hA
  have hUU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hU
  have hUU' : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hU
  have hZZ : Z * Zᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hZ
  have hP : Pᵀ = P := by
    simpa only [P, conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).isHermitian.eq
  have hQ : Q * Qᵀ = 1 := by
    simp only [Q, transpose_mul, transpose_transpose]
    simp only [mul_assoc, ← mul_assoc Z Zᵀ, hZZ, one_mul, hUU]
  have hnorm : frobeniusNorm (Q - 1) = frobeniusNorm (Z - U) := by
    rw [show Q - 1 = Uᵀ*(Z - U) by simp [Q, mul_sub, hUU]]
    exact frobeniusNorm_orthogonal_mul (by simpa only [transpose_transpose] using hUU') _
  have hUM : Uᵀ * A=P := by
    rw [← polarFactor_mul_sqrt hA]
    change Uᵀ * (U * P)=P
    rw [← mul_assoc, hUU, one_mul]
  have hZM : Zᵀ * A=Qᵀ * P := by
    conv_lhs => rw [← polarFactor_mul_sqrt hA]
    simp only [Q, transpose_mul, transpose_transpose, mul_assoc]
    rfl
  rw [hUM, hZM, trace_orthogonal_gap hP hQ]
  have h := trace_conj_mul_lower_bound hbound (Q - 1)
  rw [hnorm] at h
  change μ / 2 * frobeniusNorm (Z - U)^2 ≤ _
  linarith

/-- The polar factor minimizes distance to the matrix among all orthogonal matrices. -/
theorem frobeniusNorm_polarFactor_sub_le {A Z : Matrix n n ℝ} (hA : IsUnit A)
    (hZ : Z ∈ orthogonalGroup n ℝ) :
    frobeniusNorm (polarFactor A - A) ≤ frobeniusNorm (Z - A) := by
  have h := polarFactor_trace_gap hA hZ (μ := 0) (by simp)
  have hn (W : Matrix n n ℝ) (hW : W ∈ orthogonalGroup n ℝ) :
      frobeniusNorm W ^ 2 = Fintype.card n := by
    rw [frobeniusNorm_sq_eq_trace, (mem_orthogonalGroup_iff' n ℝ).mp hW, trace_one]
  apply (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp
  rw [frobeniusNorm_sub_sq, frobeniusNorm_sub_sq,
    hn _ (polarFactor_mem_orthogonalGroup hA), hn Z hZ]
  linarith

/-- Polar correction moves at most twice the distance to any given orthogonal anchor. -/
theorem frobeniusNorm_polarFactor_sub_orthogonal_le {A R : Matrix n n ℝ}
    (hA : IsUnit A) (hR : R ∈ orthogonalGroup n ℝ) :
    frobeniusNorm (polarFactor A - R) ≤ 2 * frobeniusNorm (A - R) := by
  have h := frobeniusNorm_polarFactor_sub_le hA hR
  have he := frobeniusNorm_sub_rev R A
  rw [he] at h
  have ht := frobeniusNorm_sub_le (polarFactor A - A) (R - A)
  rw [sub_sub_sub_cancel_right, he] at ht
  linarith

end Matrix
