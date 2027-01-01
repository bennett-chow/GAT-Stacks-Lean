/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.PolarDecomposition
import RicciFlow.Analysis.Matrix.LyapunovEstimate

/-! # Quantitative polar decomposition near the orthogonal group

The Euclidean operator norm is bounded by the explicitly named Frobenius norm.
If `A` is within operator distance `δ < 1` of an orthogonal matrix, it is invertible
and its positive polar factor is at least `(1 - δ) • 1` in the Loewner order.
A contraction has positive polar factor at most `1`.

These are pointwise spectral estimates; no eigenbasis is chosen smoothly.
Empty matrix index types are allowed.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The operator norm of a positive semidefinite real matrix is bounded by its trace. -/
theorem PosSemidef.l2_opNorm_le_trace {A : Matrix n n ℝ} (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  conv_lhs => rw [hA.isHermitian.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hA.trace_nonneg).mpr
  intro i
  change ‖hA.isHermitian.eigenvalues i‖ ≤ A.trace
  rw [Real.norm_of_nonneg (hA.eigenvalues_nonneg i), hA.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
/-- The Euclidean operator norm is at most the Frobenius norm, with constant one. -/
theorem l2_opNorm_le_frobeniusNorm (A : Matrix n n ℝ) : ‖A‖ ≤ frobeniusNorm A := by
  have h := (posSemidef_conjTranspose_mul_self A).l2_opNorm_le_trace
  rw [l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial,
    ← frobeniusNorm_sq_eq_trace] at h
  nlinarith only [h, norm_nonneg A, frobeniusNorm_nonneg A]

private theorem norm_toEuclideanCLM_of_orthogonal {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) : ‖toEuclideanCLM (𝕜 := ℝ) R x‖ = ‖x‖ := by
  apply ContinuousLinearMap.norm_map_of_mem_unitary
  exact Unitary.map_mem toEuclideanCLM hR

/-- An orthogonal matrix has Euclidean operator norm at most one, including in dimension zero. -/
theorem l2_opNorm_le_one_of_mem_orthogonalGroup {R : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) : ‖R‖ ≤ 1 := by
  rw [cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem toEuclideanCLM hR),
    one_mul]

/-- Every matrix at operator distance less than one from an orthogonal matrix is invertible. -/
theorem isUnit_of_l2_opNorm_sub_orthogonal_lt_one {A R : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ)
    (hnear : ‖A - R‖ < 1) : IsUnit A := by
  have hRR : R * Rᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hR
  have hnorm : ‖1 - Rᵀ * A‖ = ‖A - R‖ := by
    have hRR' : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hR
    rw [show 1 - Rᵀ * A = -(Rᵀ * (A - R)) by rw [mul_sub, hRR']; abel]
    rw [norm_neg]
    change ‖(star (⟨R, hR⟩ : unitary (Matrix n n ℝ)) : unitary (Matrix n n ℝ)) * (A - R)‖ = _
    exact CStarRing.norm_coe_unitary_mul _ _
  have hu : IsUnit (Rᵀ * A) := by
    have h := isUnit_one_sub_of_norm_lt_one (hnorm.trans_lt hnear)
    simpa only [sub_sub_cancel] using h
  have hr : IsUnit R := ⟨⟨R, Rᵀ, hRR, (mem_orthogonalGroup_iff' n ℝ).mp hR⟩, rfl⟩
  simpa only [← mul_assoc, hRR, one_mul] using hr.mul hu

private theorem IsHermitian.smul_one_le_of_eigenvalues {P : Matrix n n ℝ}
    (hP : P.IsHermitian) {μ : ℝ}
    (h : ∀ i, μ ≤ hP.eigenvalues i) : μ • (1 : Matrix n n ℝ) ≤ P := by
  rw [← Algebra.algebraMap_eq_smul_one]
  apply algebraMap_le_of_le_spectrum (ha := hP)
  intro r hr
  rw [hP.spectrum_real_eq_range_eigenvalues] at hr
  obtain ⟨i, rfl⟩ := hr
  exact h i

private theorem lower_norm_toEuclideanCLM_of_near_orthogonal {A R : Matrix n n ℝ}
    (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hnear : ‖A - R‖ ≤ δ)
    (x : EuclideanSpace ℝ n) : (1 - δ) * ‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) A x‖ := by
  have hd := (toEuclideanCLM (𝕜 := ℝ) (A - R)).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at hd
  have hd' : ‖toEuclideanCLM (𝕜 := ℝ) A x - toEuclideanCLM (𝕜 := ℝ) R x‖ ≤ δ * ‖x‖ := by
    calc
      _ = ‖toEuclideanCLM (𝕜 := ℝ) (A - R) x‖ := by rw [map_sub]; rfl
      _ ≤ ‖A - R‖ * ‖x‖ := hd
      _ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right hnear (norm_nonneg x)
  have hh := norm_sub_norm_le (toEuclideanCLM (𝕜 := ℝ) R x) (toEuclideanCLM (𝕜 := ℝ) A x)
  rw [norm_toEuclideanCLM_of_orthogonal hR, norm_sub_rev] at hh
  nlinarith

private theorem PosSemidef.norm_toEuclideanCLM_eigenvectorBasis {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (i : n) :
    ‖toEuclideanCLM (𝕜 := ℝ) P (hP.isHermitian.eigenvectorBasis i)‖ =
      hP.isHermitian.eigenvalues i := by
  have he : toEuclideanCLM (𝕜 := ℝ) P (hP.isHermitian.eigenvectorBasis i) =
      hP.isHermitian.eigenvalues i • hP.isHermitian.eigenvectorBasis i := by
    apply WithLp.ofLp_injective 2
    exact hP.isHermitian.mulVec_eigenvectorBasis i
  rw [he, norm_smul, hP.isHermitian.eigenvectorBasis.orthonormal.1 i, mul_one,
    Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]

/-- Operator closeness to an orthogonal matrix gives a lower bound for every singular value. -/
theorem smul_one_le_sqrt_gram_of_near_orthogonal {A R : Matrix n n ℝ}
    (hA : IsUnit A) (hR : R ∈ orthogonalGroup n ℝ)
    {δ : ℝ} (hnear : ‖A - R‖ ≤ δ) :
    (1 - δ) • (1 : Matrix n n ℝ) ≤ CFC.sqrt (Aᴴ * A) := by
  let P := CFC.sqrt (Aᴴ * A)
  have hP : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  apply hP.isHermitian.smul_one_le_of_eigenvalues
  intro i
  have h := lower_norm_toEuclideanCLM_of_near_orthogonal hR hnear
    (hP.isHermitian.eigenvectorBasis i)
  have he : ‖toEuclideanCLM (𝕜 := ℝ) A (hP.isHermitian.eigenvectorBasis i)‖ =
      hP.isHermitian.eigenvalues i := by
    conv_lhs => rw [← polarFactor_mul_sqrt hA]
    rw [map_mul, mul_apply_eq_comp,
      norm_toEuclideanCLM_of_orthogonal (polarFactor_mem_orthogonalGroup hA)]
    exact hP.norm_toEuclideanCLM_eigenvectorBasis i
  rw [he, hP.isHermitian.eigenvectorBasis.orthonormal.1 i, mul_one] at h
  exact h

/-- The positive polar factor of an invertible contraction is bounded above by the identity. -/
theorem sqrt_gram_le_one_of_l2_opNorm_le_one {A : Matrix n n ℝ} (hA : IsUnit A) (hnorm : ‖A‖ ≤ 1) :
    CFC.sqrt (Aᴴ * A) ≤ (1 : Matrix n n ℝ) := by
  let P := CFC.sqrt (Aᴴ * A)
  have hP : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hnormP : ‖P‖ ≤ 1 := by
    have he : ‖A‖ = ‖P‖ := by
      conv_lhs => rw [← polarFactor_mul_sqrt hA]
      exact CStarRing.norm_coe_unitary_mul (⟨polarFactor A, polarFactor_mem_orthogonalGroup hA⟩ :
        unitary (Matrix n n ℝ)) P
    rwa [he] at hnorm
  change P ≤ 1
  rw [← show algebraMap ℝ (Matrix n n ℝ) (1 : ℝ) = 1 from map_one _]
  apply le_algebraMap_of_spectrum_le (ha := hP.isHermitian)
  intro r hr
  have hi := hr
  rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hi
  obtain ⟨i, -⟩ := hi
  let : Nonempty n := ⟨i⟩
  exact (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem hr).trans hnormP)
end Matrix
