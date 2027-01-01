/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Hermitian

/-! Sharp contraction bounds for symmetric trace-free operators.
Source: CN15 published (3.23)–(3.24), applied to every eigenvalue. -/
noncomputable section
namespace LinearMap

/-- A trace-zero real eigenvalue list gives the improved Kato constant for
each individual eigenvalue. No largest-eigenvalue convention is needed. -/
private theorem card_mul_sq_le_card_sub_one_mul_sum_sq
    {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (htrace : ∑ i, a i = 0) (j : ι) :
    (Fintype.card ι : ℝ) * a j ^ 2 ≤
      ((Fintype.card ι : ℝ) - 1) * ∑ i, a i ^ 2 := by
  classical
  have hs := Finset.sum_erase_add (s := Finset.univ) a (Finset.mem_univ j)
  have hsq := Finset.sum_erase_add (s := Finset.univ)
    (fun i => a i ^ 2) (Finset.mem_univ j)
  have hcard : ((Finset.univ.erase j).card : ℝ) + 1 = Fintype.card ι := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ j)
  have hcs := sq_sum_le_card_mul_sum_sq (α := ℝ)
    (s := Finset.univ.erase j) (f := a)
  have hsum : ∑ i ∈ Finset.univ.erase j, a i = -a j := by
    rw [htrace] at hs
    linarith
  rw [hsum, neg_sq] at hcs
  rw [← hcard, ← hsq]
  nlinarith

/-- A genuine symmetric trace-zero operator satisfies the improved Kato bound
against its intrinsic squared trace. No eigenvalue or eigenbasis is supplied. -/
theorem finrank_mul_norm_sq_le_of_symmetric_trace_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (htrace : LinearMap.trace ℝ E T = 0) (v : E) :
    (Module.finrank ℝ E : ℝ) * ‖T v‖ ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) - 1) * LinearMap.trace ℝ E (T * T) * ‖v‖ ^ 2 := by
  classical
  let b := hT.eigenvectorBasis rfl
  let a := hT.eigenvalues rfl
  have hsum : ∑ i, a i = 0 := by
    have hh := LinearMap.trace_eq_matrix_trace ℝ b.toBasis T
    rw [hT.toMatrix_eigenvectorBasis rfl] at hh
    simpa [a, Matrix.trace_diagonal, htrace] using hh.symm
  have hsq : LinearMap.trace ℝ E (T * T) = ∑ i, a i ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.toMatrix_mul,
      hT.toMatrix_eigenvectorBasis rfl, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [a, pow_two]
  have hnorm (w : E) : ‖w‖ ^ 2 = ∑ i, (b.repr w i) ^ 2 := by
    rw [← b.repr.norm_map w, EuclideanSpace.real_norm_sq_eq]
  rw [hnorm (T v), hnorm v, hsq, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := card_mul_sq_le_card_sub_one_mul_sum_sq a hsum i
  simp only [Fintype.card_fin] at hi
  have hh := mul_le_mul_of_nonneg_right hi (sq_nonneg (b.repr v i))
  change (Module.finrank ℝ E : ℝ) * ((hT.eigenvectorBasis rfl).repr (T v) i) ^ 2 ≤ _
  rw [hT.eigenvectorBasis_apply_self_apply]
  simpa [a, b, mul_pow, mul_assoc] using hh

/-- The same bound expressed in the actual Frobenius sum for any orthonormal
basis, with no supplied trace/norm identification. -/
theorem finrank_mul_norm_sq_le_frobenius_of_symmetric_trace_zero
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (htrace : LinearMap.trace ℝ E T = 0) (v : E) :
    (Module.finrank ℝ E : ℝ) * ‖T v‖ ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) - 1) * (∑ i, ‖T (b i)‖ ^ 2) * ‖v‖ ^ 2 := by
  have hsq : LinearMap.trace ℝ E (T * T) = ∑ i, ‖T (b i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner (T * T) b]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.End.mul_apply, ← hT (b i) (T (b i)), real_inner_self_eq_norm_sq]
  rw [← hsq]
  exact finrank_mul_norm_sq_le_of_symmetric_trace_zero T hT htrace v

end LinearMap

namespace Matrix

/-- Improved Kato in matrix coordinates, with the actual Frobenius sum.
This has no chosen spectral data among its hypotheses. -/
theorem card_mul_sum_sq_mulVec_le_of_isSymm_trace_zero
    {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (htrace : A.trace = 0) (v : ι → ℝ) :
    (Fintype.card ι : ℝ) * (∑ i, (A.mulVec v) i ^ 2) ≤
      ((Fintype.card ι : ℝ) - 1) * (∑ i, ∑ j, A i j ^ 2) * (∑ i, v i ^ 2) := by
  classical
  let E := EuclideanSpace ℝ ι
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let T : E →ₗ[ℝ] E := A.toEuclideanLin
  have hT : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have ht : LinearMap.trace ℝ E T = 0 := by
    change LinearMap.trace ℝ E (A.toLin b b) = 0
    rw [Matrix.trace_toLin_eq, htrace]
  have hmat : LinearMap.toMatrix b b T = A := by
    exact LinearMap.toMatrix_toLin b b A
  have hsq : LinearMap.trace ℝ E (T * T) = ∑ i, ∑ j, A i j ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_mul, hmat]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA.apply i j]
    ring
  have h := LinearMap.finrank_mul_norm_sq_le_of_symmetric_trace_zero T hT ht (WithLp.toLp 2 v)
  have happ : T (WithLp.toLp 2 v) = WithLp.toLp 2 (A.mulVec v) := rfl
  rw [hsq, happ, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
  simpa only [E, finrank_euclideanSpace, WithLp.toLp_ofLp] using h

end Matrix
