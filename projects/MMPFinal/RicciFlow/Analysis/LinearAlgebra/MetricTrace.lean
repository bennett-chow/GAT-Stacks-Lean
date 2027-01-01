/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Trace of a symmetrized metric variation

The Gram inverse cancels the metric in the trace of a symmetrized linear
variation. This algebraic identity supplies the factor two in the divergence
evolution of a Riemannian volume Jacobian.
-/

open scoped Matrix
namespace Matrix
/-- The trace of the inverse metric times its symmetrized linear variation. -/
theorem trace_inv_mul_symmetrized
    {n : Type*} [Fintype n] [DecidableEq n]
    (G A : Matrix n n ℝ) (hG : IsUnit G.det) :
    (G⁻¹ * (A.transpose * G + G * A)).trace = 2 * A.trace := by
  rw [mul_add, trace_add, ← mul_assoc, trace_mul_cycle,
    mul_nonsing_inv G hG, one_mul, ← mul_assoc,
    nonsing_inv_mul G hG, one_mul, trace_transpose]
  ring
end Matrix

noncomputable section
open scoped BigOperators Matrix
namespace LinearMap
/-- Basis-independent trace recovered from an invertible Gram matrix. -/
theorem trace_gram_inv_mul_symmetrized
    {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : Module.Basis ι ℝ V) (A : V →ₗ[ℝ] V)
    (hG : IsUnit (Matrix.of (fun i j => B (e i) (e j))).det) :
    ((Matrix.of (fun i j => B (e i) (e j)))⁻¹ *
      Matrix.of (fun i j => B (A (e i)) (e j) + B (e i) (A (e j)))).trace =
      2 * LinearMap.trace ℝ V A := by
  let G := Matrix.of (fun i j => B (e i) (e j))
  let a := LinearMap.toMatrix e e A
  have hl (i j : ι) : B (A (e i)) (e j) = (a.transpose * G) i j := by
    rw [← e.sum_repr (A (e i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      a, G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, LinearMap.toMatrix_apply]
  have hr (i j : ι) : B (e i) (A (e j)) = (G * a) i j := by
    rw [← e.sum_repr (A (e j))]
    simp only [map_sum, map_smul, smul_eq_mul, a, G, Matrix.mul_apply, Matrix.of_apply,
      LinearMap.toMatrix_apply]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hK : Matrix.of (fun i j => B (A (e i)) (e j) + B (e i) (A (e j))) =
      a.transpose * G + G * a := by
    ext i j
    exact congrArg₂ (· + ·) (hl i j) (hr i j)
  rw [hK]
  exact (Matrix.trace_inv_mul_symmetrized G a hG).trans
    (congrArg (2 * ·) (LinearMap.trace_eq_matrix_trace ℝ e A).symm)
end LinearMap

