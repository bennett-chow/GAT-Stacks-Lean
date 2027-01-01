/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Log determinant comparison for two Hermitian forms

The relative endomorphism need not be Hermitian in the given coordinates.
Conjugate by a factor of the inverse metric before using the spectral theorem.
-/

open scoped ComplexOrder MatrixOrder

namespace Matrix.PosDef

variable {n : Type*} [Fintype n] [DecidableEq n] {A G : Matrix n n ℂ}

private theorem relative_spectrum (hA : A.PosDef) (hG : G.PosDef) :
    ∃ f : n → ℝ, (∀ i, 0 < f i) ∧
      (G⁻¹ * A).trace.re = ∑ i, f i ∧
      Real.log (A.det / G.det).re = ∑ i, Real.log (f i) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.inv.posSemidef.nonneg
  rw [star_eq_conjTranspose] at hB
  have hdet : (B * A * Bᴴ).det = A.det / G.det := by
    have eq := congrArg det hB
    rw [det_nonsing_inv, Ring.inverse_eq_inv, det_mul] at eq
    rw [det_mul, det_mul, div_eq_mul_inv, eq]
    ring
  have pos : (B * A * Bᴴ).PosDef := by
    apply (hA.posSemidef.mul_mul_conjTranspose_same B).posDef_iff_isUnit.mpr
    rw [isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero hA.det_pos.ne' hG.det_pos.ne')
  refine ⟨pos.1.eigenvalues, pos.eigenvalues_pos, ?_, ?_⟩
  · rw [hB, ← trace_mul_cycle B A Bᴴ, pos.1.trace_eq_sum_eigenvalues,
      ← RCLike.ofReal_sum]
    rfl
  · rw [← hdet, pos.1.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    change Real.log (∏ i, pos.1.eigenvalues i) = _
    rw [Real.log_prod (fun i _ => (pos.eigenvalues_pos i).ne')]

/-- Tangent plane inequality at the reference form, with no commutativity
assumption on the forms. -/
theorem log_det_ratio_le_trace (hA : A.PosDef) (hG : G.PosDef) :
    Real.log (A.det / G.det).re ≤ (G⁻¹ * A).trace.re - Fintype.card n := by
  obtain ⟨f, hf, ht, hd⟩ := relative_spectrum hA hG
  rw [ht, hd]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Real.log_le_sub_one_of_pos (hf i))
  simpa [Finset.sum_sub_distrib] using h

private theorem log_loss {j x : ℝ} (hj : 0 < j) (hx : 0 < x) :
    -(1 / j) ≤ j * (x - 1) - (j + 1) * Real.log x := by
  have hy : 0 < 1 + 1 / j := by positivity
  have a := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at a
  have b := Real.log_le_sub_one_of_pos hy
  have c := mul_le_mul_of_nonneg_left a (show 0 ≤ j + 1 by linarith)
  rw [mul_sub (j + 1) (x / _), show (j + 1) * (x / (1 + 1 / j)) = j * x by
    field_simp] at c
  have d := mul_le_mul_of_nonneg_left b (show 0 ≤ j + 1 by linarith)
  have e : j * (1 / j) = 1 := by field_simp
  linarith

/-- Backward differences give the weight `j + 1` on the logarithm but only
`j` on the trace. The loss is at most dimension divided by remaining steps. -/
theorem weighted_log_det_ratio (hA : A.PosDef) (hG : G.PosDef) {j : ℝ} (hj : 0 < j) :
    -((Fintype.card n : ℝ) / j) ≤
      j * ((G⁻¹ * A).trace.re - Fintype.card n) - (j + 1) * Real.log (A.det / G.det).re := by
  obtain ⟨f, hf, ht, hd⟩ := relative_spectrum hA hG
  rw [ht, hd]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => log_loss hj (hf i))
  simpa [Finset.sum_sub_distrib, ← Finset.mul_sum, div_eq_mul_inv] using h

end Matrix.PosDef
