import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Bilinear matrix trace and frame conjugation

The matrix entries may be differential forms of fixed degree, so they need not
form a ring. This module needs only a bilinear product and real scalar matrix
coefficients. Its conjugation identity is pointwise algebra and therefore also
applies to coefficients of a varying transition function at each point.
-/

namespace IndexTheory.Index

noncomputable section
open scoped BigOperators

variable {n V W : Type*} [Fintype n]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Scalar multiplication on the left of a matrix with module-valued entries. -/
def scalarMatrixLeft (P : Matrix n n ℝ) (A : Matrix n n V) : Matrix n n V :=
  fun i j => ∑ k, P i k • A k j

/-- Scalar multiplication on the right of a matrix with module-valued entries. -/
def scalarMatrixRight (A : Matrix n n V) (P : Matrix n n ℝ) : Matrix n n V :=
  fun i j => ∑ k, P k j • A i k

/-- Matrix trace with multiplication replaced by a bilinear product. -/
def bilinearMatrixTrace (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (A C : Matrix n n V) : W :=
  ∑ i, ∑ j, B (A i j) (C j i)

theorem scalarMatrixLeft_assoc (P Q : Matrix n n ℝ) (A : Matrix n n V) :
    scalarMatrixLeft P (scalarMatrixLeft Q A) = scalarMatrixLeft (P * Q) A := by
  ext i j
  simp only [scalarMatrixLeft, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem scalarMatrixRight_assoc (A : Matrix n n V) (P Q : Matrix n n ℝ) :
    scalarMatrixRight (scalarMatrixRight A P) Q = scalarMatrixRight A (P * Q) := by
  ext i j
  simp only [scalarMatrixRight, Matrix.mul_apply, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem scalarMatrixLeft_right (P : Matrix n n ℝ) (A : Matrix n n V)
    (Q : Matrix n n ℝ) :
    scalarMatrixLeft P (scalarMatrixRight A Q) =
      scalarMatrixRight (scalarMatrixLeft P A) Q := by
  ext i j
  simp only [scalarMatrixLeft, scalarMatrixRight, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

@[simp] theorem scalarMatrixLeft_one [DecidableEq n] (A : Matrix n n V) :
    scalarMatrixLeft 1 A = A := by
  ext i j
  simp [scalarMatrixLeft, Matrix.one_apply]

@[simp] theorem scalarMatrixRight_one [DecidableEq n] (A : Matrix n n V) :
    scalarMatrixRight A 1 = A := by
  ext i j
  simp [scalarMatrixRight, Matrix.one_apply]

theorem bilinearMatrixTrace_left (B : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (P : Matrix n n ℝ) (A C : Matrix n n V) :
    bilinearMatrixTrace B (scalarMatrixLeft P A) C =
      bilinearMatrixTrace B A (scalarMatrixRight C P) := by
  simp only [bilinearMatrixTrace, scalarMatrixLeft, scalarMatrixRight,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem bilinearMatrixTrace_right (B : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (P : Matrix n n ℝ) (A C : Matrix n n V) :
    bilinearMatrixTrace B (scalarMatrixRight A P) C =
      bilinearMatrixTrace B A (scalarMatrixLeft P C) := by
  simp only [bilinearMatrixTrace, scalarMatrixLeft, scalarMatrixRight,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  congr 1
  funext i
  rw [Finset.sum_comm]

/-- Conjugation invariance without assuming a multiplication on the entry space.
The same inverse relation cancels both paired frame indices. -/
theorem bilinearMatrixTrace_conjugate [DecidableEq n]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (P Q : Matrix n n ℝ)
    (hPQ : P * Q = 1) (A : Matrix n n V) :
    bilinearMatrixTrace B (scalarMatrixLeft Q (scalarMatrixRight A P))
        (scalarMatrixLeft Q (scalarMatrixRight A P)) =
      bilinearMatrixTrace B A A := by
  rw [bilinearMatrixTrace_left, ← scalarMatrixLeft_right,
    scalarMatrixRight_assoc, hPQ, scalarMatrixRight_one,
    bilinearMatrixTrace_right, scalarMatrixLeft_assoc, hPQ,
    scalarMatrixLeft_one]

end
end IndexTheory.Index
