/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Det
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Determinant and positive square-root density differentials -/

public section
noncomputable section
open scoped Matrix Matrix.Norms.Operator

namespace Smoothability.MatrixDensity

/-- Jacobi's directional identity, using the original nonsingular matrix inverse. -/
theorem fderiv_det_apply_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : IsUnit A.det) :
    fderiv ℝ Matrix.det A B = A.det * Matrix.trace (A⁻¹ * B) := by
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix n n ℝ)) A
  let T : Matrix n n ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℝ ℝ)
  have hbase : HasFDerivAt (Matrix.det : Matrix n n ℝ → ℝ)
      (fderiv ℝ Matrix.det A) (L 1) := by
    have hL : L 1 = A := by
      change A * 1 = A
      exact Matrix.mul_one A
    rw [hL]
    exact (Matrix.differentiable_det (n := n) (𝕜 := ℝ) A).hasFDerivAt
  have hleft : HasFDerivAt (fun X : Matrix n n ℝ => (A * X).det)
      ((fderiv ℝ Matrix.det A).comp L) 1 :=
    hbase.comp 1 L.hasFDerivAt
  have hright : HasFDerivAt (fun X : Matrix n n ℝ => (A * X).det)
      (A.det • T) 1 := by
    have h := (Matrix.hasFDerivAt_det_one (n := n) (𝕜 := ℝ)).const_mul A.det
    have hf : (fun X : Matrix n n ℝ => (A * X).det) =
        (fun X => A.det * X.det) := funext (Matrix.det_mul A)
    rw [hf]
    exact h
  have heq := congrArg (fun D : Matrix n n ℝ →L[ℝ] ℝ => D (A⁻¹ * B))
    (hleft.unique hright)
  change fderiv ℝ Matrix.det A (A * (A⁻¹ * B)) =
    A.det * Matrix.trace (A⁻¹ * B) at heq
  simpa only [A.mul_nonsing_inv_cancel_left B hA] using heq

/-- The square-root determinant derivative, for its actual positive branch.
This supplies the matrix density differential before any chart identification. -/
theorem fderiv_sqrt_det_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : 0 < A.det) :
    fderiv ℝ (fun X : Matrix n n ℝ => Real.sqrt X.det) A B =
      (Real.sqrt A.det / 2) * Matrix.trace (A⁻¹ * B) := by
  have h := ((Matrix.differentiable_det (n := n) (𝕜 := ℝ) A).hasFDerivAt).sqrt hA.ne'
  have hd := congrArg (fun D : Matrix n n ℝ →L[ℝ] ℝ => D B) h.fderiv
  refine hd.trans ?_
  change (1 / (2 * Real.sqrt A.det)) * fderiv ℝ Matrix.det A B = _
  rw [fderiv_det_apply_of_isUnit A B (isUnit_iff_ne_zero.mpr hA.ne')]
  have hs : Real.sqrt A.det ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have he : (1 / (2 * Real.sqrt A.det)) * A.det = Real.sqrt A.det / 2 := by
    have hsq := Real.sq_sqrt hA.le
    field_simp
    nlinarith
  rw [← mul_assoc, he]

end Smoothability.MatrixDensity
