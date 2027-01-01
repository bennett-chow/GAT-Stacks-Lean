/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.OrientedNormalForm

/-! # A right quaternion normal form preserving every left factor -/

namespace IndexTheory.TwoSidedChar

open IndexTheory.SphericalCotangentDefect IndexTheory.SU2Character
open scoped Quaternion Matrix

/-- A single positive orthogonal frame normalizes the right factor and preserves
all left factors. This compatibility is essential for two-sided actions. -/
theorem exists_pos_orthogonal_rightCircle (u : unitary ℍ) :
    ∃ (β : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ a : ℍ,
      twoMat a (u : ℍ) =
        P * twoMat a (Quaternion.coeComplex (β : ℂ)) * Pᵀ := by
  obtain ⟨v, hv, hmul⟩ := Quaternion.exists_unit_intertwiner_normal (u : ℍ)
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hvi : Quaternion.normSq v⁻¹ = 1 := by rw [map_inv₀, hv, inv_one]
  let β : Circle := ⟨⟨(u : ℍ).re, imNorm (u : ℍ)⟩, by
    change (⟨(u : ℍ).re, imNorm (u : ℍ)⟩ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    norm_num only [Complex.normSq_apply, one_pow]
    have hn := normSq_eq_one_of_mem_unitary u.property
    rw [Quaternion.normSq_def'] at hn
    nlinarith [imNorm_sq (u : ℍ)]⟩
  let P := twoMat 1 v⁻¹
  have hP : Pᵀ * P = 1 := twoMat_transpose_mul (by simp) hvi
  have hQ : twoMat 1 v * P = 1 := by
    rw [twoMat_mul, one_mul, mul_inv_cancel₀ hv0, twoMat_one]
  have ht : Pᵀ = twoMat 1 v := by
    calc Pᵀ = Pᵀ * (P * twoMat 1 v) := by
           rw [mul_eq_one_comm.mp hQ, Matrix.mul_one]
      _ = twoMat 1 v := by rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  refine ⟨β, P, hP, ?_, ?_⟩
  · dsimp [P, twoMat]
    rw [Matrix.det_mul, det_leftMulMatrix, det_rightConjMulMatrix, hvi]
    simp
  · intro a
    rw [ht]
    change twoMat a (u : ℍ) = twoMat 1 v⁻¹ *
      twoMat a (⟨(u : ℍ).re, imNorm (u : ℍ), 0, 0⟩ : ℍ) * twoMat 1 v
    rw [twoMat_mul, twoMat_mul, one_mul, mul_one]
    congr 1
    rw [mul_assoc, ← hmul, ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]

end IndexTheory.TwoSidedChar
