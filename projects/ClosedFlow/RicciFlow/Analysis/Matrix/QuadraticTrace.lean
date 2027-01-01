/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.Order

/-! # Metric trace bounds from quadratic form bounds -/

noncomputable section
open Matrix
open scoped MatrixOrder
namespace RicciFlow.Analysis.Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The trace of the product of two positive semidefinite real matrices is
nonnegative, even though their product need not be symmetric. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (A * B) := by
  classical
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have h := (hB.mul_mul_conjTranspose_same (CFC.sqrt A)).trace_nonneg
  rw [hS, Matrix.trace_mul_cycle] at h
  simpa only [CFC.sqrt_mul_sqrt_self A hA.nonneg] using h

/-- Two quadratic-order bounds yield the exact dimension times constant bound
on the metric trace. -/
theorem abs_trace_inv_mul_le_card_mul {G B : Matrix n n ℝ} {C : ℝ}
    (hG : G.PosDef) (hupper : (C • G - B).PosSemidef)
    (hlower : (C • G + B).PosSemidef) :
    |Matrix.trace (G⁻¹ * B)| ≤ (Fintype.card n : ℝ) * C := by
  have hu := trace_mul_nonneg_of_posSemidef hG.inv.posSemidef hupper
  have hl := trace_mul_nonneg_of_posSemidef hG.inv.posSemidef hlower
  have hi : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  rw [Matrix.mul_sub, Matrix.mul_smul, hi, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one] at hu
  rw [Matrix.mul_add, Matrix.mul_smul, hi, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one] at hl
  rw [smul_eq_mul] at hu hl
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
end RicciFlow.Analysis.Matrix
