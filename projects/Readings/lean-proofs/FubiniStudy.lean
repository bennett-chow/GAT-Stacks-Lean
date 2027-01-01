/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Order
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.LinearCombination

/-! # The Fubini–Study potential is strictly plurisubharmonic

Source: DG Stacks, `kahler-potentials.html#projective-space` and `#positivity`.

On `ℂⁿ` let `φ(z) = log(1 + |z|²)` with `|z|² = ∑ᵢ |zᵢ|²`, the Fubini–Study potential in an
affine chart of `ℂℙⁿ`. Its complex Hessian `∂²φ/∂zⱼ∂z̄ₖ` is the matrix
`Hⱼₖ = ((1 + |z|²) δⱼₖ − z̄ⱼ zₖ) / (1 + |z|²)²`.
This file proves the algebraic facts about this explicit matrix:

* `hessian_posDef`: `H` is Hermitian positive definite. For `ξ ≠ 0`,
  `ξ̄ᵀ H ξ = ((1 + |z|²)|ξ|² − |∑ₖ zₖ ξₖ|²) / (1 + |z|²)² ≥ |ξ|² / (1 + |z|²)² > 0`
  by Cauchy–Schwarz.
* `hessian_det`: `det H = (1 + |z|²)^{-(n+1)}`, by the matrix determinant lemma.

The identification of `H` with the Wirtinger Hessian of `log(1 + |z|²)` is not proved here.
-/

namespace RicciFlow.Complex.FubiniStudy

open Matrix
open scoped ComplexOrder

/-- Cauchy–Schwarz on `ℂⁿ` for the bilinear pairing `∑ₖ zₖ xₖ`:
`|∑ₖ zₖ xₖ|² ≤ |z|² |x|²`, where `|z|² = ∑ᵢ |zᵢ|²`. Proved by the triangle inequality
and the real Cauchy–Schwarz inequality for the moduli. -/
theorem normSq_sum_mul_le {n : ℕ} (z x : Fin n → ℂ) :
    Complex.normSq (∑ k, z k * x k) ≤
      (∑ i, Complex.normSq (z i)) * ∑ i, Complex.normSq (x i) := by
  have h1 : ‖∑ k, z k * x k‖ ≤ ∑ k, ‖z k‖ * ‖x k‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖z k‖) (fun k => ‖x k‖)
  simp only [Complex.normSq_eq_norm_sq]
  calc ‖∑ k, z k * x k‖ ^ 2 ≤ (∑ k, ‖z k‖ * ‖x k‖) ^ 2 := by gcongr
    _ ≤ _ := h2

/-- With `w = 1 + |z|²` (any nonzero real `w` here), the Fubini–Study matrix
`((w δⱼₖ − z̄ⱼ zₖ) / w²)` equals `w⁻¹ I − w⁻² z̄ zᵀ`. The hypothesis `w ≠ 0` lets us
clear the denominators entrywise. -/
theorem hessian_eq_smul_sub {n : ℕ} (z : Fin n → ℂ) (w : ℝ) (hw : w ≠ 0) :
    (Matrix.of fun j k : Fin n =>
      ((w : ℂ) * (if j = k then 1 else 0) - star (z j) * z k) / (w : ℂ) ^ 2) =
      (w : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) - ((w : ℂ) ^ 2)⁻¹ • vecMulVec (star z) z := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  ext j k
  by_cases h : j = k
  · subst h; simp [vecMulVec_apply]; field_simp
  · simp [h, Matrix.one_apply_ne h, vecMulVec_apply]; field_simp

/-- The same matrix as a scalar times a rank-one perturbation of the identity:
`w⁻¹ (I + (−w⁻¹ z̄) zᵀ)`, written with column and row matrices so that the matrix
determinant lemma applies. Uses `w ≠ 0`. -/
theorem hessian_eq_smul_one_add {n : ℕ} (z : Fin n → ℂ) (w : ℝ) (hw : w ≠ 0) :
    (Matrix.of fun j k : Fin n =>
      ((w : ℂ) * (if j = k then 1 else 0) - star (z j) * z k) / (w : ℂ) ^ 2) =
      (w : ℂ)⁻¹ • (1 + replicateCol Unit (-(w : ℂ)⁻¹ • star z) * replicateRow Unit z) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  ext j k
  by_cases h : j = k
  · subst h; simp [replicateCol, replicateRow, Matrix.mul_apply]; field_simp; ring
  · simp [h, Matrix.one_apply_ne h, replicateCol, replicateRow, Matrix.mul_apply]; field_simp

/-- The Hermitian square norm `ξ̄ · ξ = ∑ᵢ |ξᵢ|²`, as a real number cast into `ℂ`. -/
theorem star_dotProduct_self_eq {n : ℕ} (x : Fin n → ℂ) :
    star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    Complex.star_def]

/-- The Hermitian form of `a I − b z̄ zᵀ` at `ξ` is
`a |ξ|² − b |⟨z, ξ⟩|²`, where `⟨z, ξ⟩ = ∑ₖ zₖ ξₖ` and the convention for the form is
`ξ̄ᵀ M ξ = ∑ⱼₖ ξ̄ⱼ Mⱼₖ ξₖ`. -/
theorem quadForm_eq {n : ℕ} (z x : Fin n → ℂ) (a b : ℂ) :
    star x ⬝ᵥ ((a • (1 : Matrix (Fin n) (Fin n) ℂ) - b • vecMulVec (star z) z) *ᵥ x) =
      a * (star x ⬝ᵥ x) - b * (star (z ⬝ᵥ x) * (z ⬝ᵥ x)) := by
  simp only [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dotProduct_star]
  ring

/-- **The Fubini–Study matrix is positive definite.** For `z ∈ ℂⁿ` put `w = 1 + |z|²`
and `Hⱼₖ = (w δⱼₖ − z̄ⱼ zₖ) / w²`, the complex Hessian of `log(1 + |z|²)`. Then `H` is
Hermitian and `ξ̄ᵀ H ξ = (w |ξ|² − |⟨z, ξ⟩|²) / w² ≥ |ξ|² / w² > 0` for `ξ ≠ 0`.
The lower bound is Cauchy–Schwarz `|⟨z, ξ⟩|² ≤ |z|² |ξ|²`; the `1` in `w` is what makes
the bound strict. The order on `ℂ` is `Complex.partialOrder` (scope `ComplexOrder`). -/
theorem hessian_posDef {n : ℕ} (z : Fin n → ℂ) :
    (Matrix.of fun j k : Fin n =>
      (((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) * (if j = k then 1 else 0) - star (z j) * z k) /
        ((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) ^ 2).PosDef := by
  set s : ℝ := ∑ i, Complex.normSq (z i) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hw : (0 : ℝ) < 1 + s := by linarith
  rw [hessian_eq_smul_sub z (1 + s) hw.ne', posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext j k
    by_cases h : j = k
    · subst h; simp [vecMulVec_apply, conjTranspose_apply, mul_comm]
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), vecMulVec_apply,
        conjTranspose_apply, mul_comm]
  · rw [quadForm_eq, star_dotProduct_self_eq]
    set N : ℝ := ∑ i, Complex.normSq (x i) with hN
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hN0 : 0 < N := Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
    have hc : star (z ⬝ᵥ x) * (z ⬝ᵥ x) = ((Complex.normSq (z ⬝ᵥ x) : ℝ) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    have hCS : Complex.normSq (z ⬝ᵥ x) ≤ s * N := normSq_sum_mul_le z x
    rw [hc]
    have key : ((1 + s : ℝ) : ℂ)⁻¹ * (N : ℂ) - (((1 + s : ℝ) : ℂ) ^ 2)⁻¹ *
        ((Complex.normSq (z ⬝ᵥ x) : ℝ) : ℂ) =
        (((1 + s) * N - Complex.normSq (z ⬝ᵥ x)) / (1 + s) ^ 2 : ℝ) := by
      push_cast; field_simp
    rw [key, Complex.zero_lt_real]
    apply div_pos _ (by positivity)
    nlinarith

/-- **Determinant of the Fubini–Study matrix**: `det H = (1 + |z|²)^{-(n+1)}`.
Writing `H = w⁻¹ (I − w⁻¹ z̄ zᵀ)` with `w = 1 + |z|²`, the factor `w⁻¹` contributes `w⁻ⁿ`
and the matrix determinant lemma gives `1 − |z|²/w = 1/w`. -/
theorem hessian_det {n : ℕ} (z : Fin n → ℂ) :
    (Matrix.of fun j k : Fin n =>
      (((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) * (if j = k then 1 else 0) - star (z j) * z k) /
        ((1 + ∑ i, Complex.normSq (z i) : ℝ) : ℂ) ^ 2).det =
      (((1 + ∑ i, Complex.normSq (z i)) ^ (n + 1) : ℝ) : ℂ)⁻¹ := by
  set s : ℝ := ∑ i, Complex.normSq (z i) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hw : (0 : ℝ) < 1 + s := by linarith
  have hzz : z ⬝ᵥ star z = (s : ℂ) := by
    rw [dotProduct_comm, star_dotProduct_self_eq]
  rw [hessian_eq_smul_one_add z (1 + s) hw.ne', det_smul,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hzz, Fintype.card_fin]
  have hw' : ((1 + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  push_cast at hw' ⊢
  rw [pow_succ, mul_inv, inv_pow]
  congr 1
  have h1 : (1 + (s : ℂ))⁻¹ * (1 + s) = 1 := inv_mul_cancel₀ hw'
  rw [smul_eq_mul]
  linear_combination (-1 : ℂ) * h1

end RicciFlow.Complex.FubiniStudy
