/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import IndexTheory.Algebra.TwoSidedRotation

/-! # Positive orthogonal quaternion normal forms in real four-space -/

open scoped Quaternion Matrix
open IndexTheory.SphericalCotangentDefect IndexTheory.SU2Character

namespace Quaternion

/-- A quaternion can be intertwined with its complex normal form by a unit quaternion. -/
theorem exists_unit_intertwiner_normal (a : ℍ) :
    ∃ v : ℍ, normSq v = 1 ∧
      v * a = (⟨a.re, imNorm a, 0, 0⟩ : ℍ) * v := by
  obtain ⟨v, hv, hmul⟩ := exists_mul_eq_mul_normal a
  have hn : 0 < normSq v :=
    lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_eq_zero.not.mpr hv))
  let r := (Real.sqrt (normSq v))⁻¹
  refine ⟨r • v, ?_, ?_⟩
  · rw [normSq_smul, inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  · rw [smul_mul_assoc, hmul, mul_smul_comm]

end Quaternion

namespace IndexTheory.TwoSidedChar

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem standardMatrix_eq_twoMat (R : E4 ≃ₗᵢ[ℝ] E4) (a b : ℍ)
    (h : ∀ y, R y = Quaternion.linearIsometryEquivTuple
      (a * Quaternion.linearIsometryEquivTuple.symm y * star b)) :
    standardMatrix R.toLinearEquiv.toLinearMap = twoMat a b := by
  ext i j
  rw [standardMatrix_apply]
  change (R (EuclideanSpace.single j 1)) i = _
  rw [h]
  fin_cases i <;> fin_cases j <;>
    simp [twoMat, leftMulMatrix, rightConjMulMatrix, Matrix.mul_apply, Fin.sum_univ_four]
      <;> ring

/-- Every real four-dimensional rotation is positively orthogonally conjugate to
two complex quaternion factors. No finite-order or freeness assumption is needed. -/
theorem exists_pos_orthogonal_twoCircle (R : E4 ≃ₗᵢ[ℝ] E4)
    (hdet : LinearMap.det R.toLinearEquiv.toLinearMap = 1) :
    ∃ (α β : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix R.toLinearEquiv.toLinearMap =
        P * twoMat ⟨(α : ℂ).re, (α : ℂ).im, 0, 0⟩
          ⟨(β : ℂ).re, (β : ℂ).im, 0, 0⟩ * Pᵀ := by
  obtain ⟨a, b, ha, hb, hR⟩ := exists_twoSided R hdet
  obtain ⟨v, hv, hva⟩ := Quaternion.exists_unit_intertwiner_normal a
  obtain ⟨w, hw, hwb⟩ := Quaternion.exists_unit_intertwiner_normal b
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hvi : Quaternion.normSq v⁻¹ = 1 := by rw [map_inv₀, hv, inv_one]
  have hwi : Quaternion.normSq w⁻¹ = 1 := by rw [map_inv₀, hw, inv_one]
  let α : Circle := ⟨⟨a.re, imNorm a⟩, by
    change (⟨a.re, imNorm a⟩ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    norm_num only [Complex.normSq_apply, one_pow]
    have hn := ha
    rw [Quaternion.normSq_def'] at hn
    nlinarith [imNorm_sq a]⟩
  let β : Circle := ⟨⟨b.re, imNorm b⟩, by
    change (⟨b.re, imNorm b⟩ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    norm_num only [Complex.normSq_apply, one_pow]
    have hn := hb
    rw [Quaternion.normSq_def'] at hn
    nlinarith [imNorm_sq b]⟩
  let P := twoMat v⁻¹ w⁻¹
  have hP : Pᵀ * P = 1 := twoMat_transpose_mul hvi hwi
  have hQ : twoMat v w * P = 1 := by
    rw [twoMat_mul, mul_inv_cancel₀ hv0, mul_inv_cancel₀ hw0, twoMat_one]
  have ht : Pᵀ = twoMat v w := by
    calc Pᵀ = Pᵀ * (P * twoMat v w) := by rw [mul_eq_one_comm.mp hQ, Matrix.mul_one]
      _ = twoMat v w := by rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  refine ⟨α, β, P, hP, ?_, ?_⟩
  · dsimp [P, twoMat]
    rw [Matrix.det_mul, det_leftMulMatrix, det_rightConjMulMatrix, hvi, hwi]
    norm_num
  · rw [standardMatrix_eq_twoMat R a b hR, ht]
    change twoMat a b = twoMat v⁻¹ w⁻¹ *
      twoMat ⟨a.re, imNorm a, 0, 0⟩ ⟨b.re, imNorm b, 0, 0⟩ *
        twoMat v w
    rw [twoMat_mul, twoMat_mul]
    congr 1
    · rw [mul_assoc, ← hva, ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
    · rw [mul_assoc, ← hwb, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]

end IndexTheory.TwoSidedChar
