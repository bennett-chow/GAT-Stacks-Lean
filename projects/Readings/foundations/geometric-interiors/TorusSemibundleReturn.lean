/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The return map on the double cover of a torus semi-bundle

The top and bottom markings of either interval bundle differ by a half
translation with linear part diag(1,-1). The return map records both
marking changes and the torus gluing in each direction.
-/

set_option autoImplicit false
noncomputable section

open Matrix

namespace RicciFlow.Geometrization.TorusSemibundleReturn

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
abbrev Torus := Fin 2 → AddCircle (1 : ℝ)

/-- Interpret a winding matrix on lattice vectors, lifted coordinates, or torus points. -/
def coordMap {G : Type*} [AddCommGroup G] (A : Mat) (u : Fin 2 → G) : Fin 2 → G :=
  fun i => ∑ j, A i j • u j

private theorem coordMap_add {G : Type*} [AddCommGroup G] (A : Mat) (v w : Fin 2 → G) :
    coordMap A (v + w) = coordMap A v + coordMap A w := by
  ext i
  simp [coordMap, Finset.sum_add_distrib]

private theorem coordMap_mul {G : Type*} [AddCommGroup G] (A B : Mat) (v : Fin 2 → G) :
    coordMap (A * B) v = coordMap A (coordMap B v) := by
  ext i
  simp only [coordMap, Matrix.mul_apply, Fin.sum_univ_two, add_smul, mul_smul, smul_add]
  abel

private theorem coordMap_one {G : Type*} [AddCommGroup G] (v : Fin 2 → G) :
    coordMap 1 v = v := by
  ext i
  simp [coordMap, Matrix.one_apply]

/-- Linear part of the face identification on one thickened Klein bottle. -/
def mirror : Mat := !![1,0;0,-1]

def halfShift : Torus := ![((1 / 2 : ℝ) : AddCircle (1 : ℝ)),0]

/-- Switch from one face marking to the other on the actual coordinate torus. -/
def faceChange (u : Torus) : Torus := coordMap mirror u + halfShift

/-- Negating the second coordinate and adding a half turn to the first is
an involution of the actual torus, including its translation. -/
theorem faceChange_involutive : Function.Involutive faceChange := by
  intro u
  have half : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact AddCircle.coe_period 1
  have first (v : Torus) : faceChange v 0 = v 0 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    simp [faceChange, halfShift, coordMap, mirror, Fin.sum_univ_two]
  have second (v : Torus) : faceChange v 1 = -v 1 := by
    simp [faceChange, halfShift, coordMap, mirror, Fin.sum_univ_two]
  ext i
  fin_cases i
  · change faceChange (faceChange u) 0 = u 0
    rw [first, first, add_assoc, half, add_zero]
  · change faceChange (faceChange u) 1 = u 1
    rw [second, second, neg_neg]

/-- The inverse matrix when det A = -1. -/
def reversed (A : Mat) : Mat := !![-A 1 1, A 0 1; A 1 0, -A 0 0]

theorem inverse_products (A : Mat) (h : A.det = -1) :
    reversed A * A = 1 ∧ A * reversed A = 1 := by
  rw [Matrix.det_fin_two] at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [reversed, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- The inverse action on the torus, including every nonzero winding in the gluing. -/
theorem torus_gluing_inverse (A : Mat) (h : A.det = -1) (u : Torus) :
    coordMap (reversed A) (coordMap A u) = u ∧ coordMap A (coordMap (reversed A) u) = u := by
  obtain ⟨left, right⟩ := inverse_products A h
  simp [← coordMap_mul, left, right, coordMap_one]

def returnMatrix (A : Mat) : Mat := mirror * reversed A * mirror * A

/-- Make the two face changes and cross the gluing once in each direction.
The constant term is retained on the actual torus. -/
theorem affine_return (A : Mat) (u : Torus) :
    faceChange (coordMap (reversed A) (faceChange (coordMap A u))) =
      coordMap (returnMatrix A) u + (coordMap (mirror * reversed A) halfShift + halfShift) := by
  simp only [faceChange, returnMatrix, coordMap_mul, coordMap_add, add_assoc]

/-- Differences of torus points see exactly the return matrix. -/
theorem return_on_differences (A : Mat) (u v : Torus) :
    faceChange (coordMap (reversed A) (faceChange (coordMap A (u + v)))) -
      faceChange (coordMap (reversed A) (faceChange (coordMap A u))) =
      coordMap (returnMatrix A) v := by
  rw [affine_return, affine_return, coordMap_add]
  abel

/-- The rank-two return matrix in the marked boundary basis. -/
theorem return_entries (A : Mat) :
    returnMatrix A = !![-(A 0 0 * A 1 1 + A 0 1 * A 1 0), -(2 * A 0 1 * A 1 1);
      -(2 * A 0 0 * A 1 0), -(A 0 0 * A 1 1 + A 0 1 * A 1 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [returnMatrix, mirror, reversed,
    Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem return_det (A : Mat) (h : A.det = -1) : (returnMatrix A).det = 1 := by
  rw [return_entries, Matrix.det_fin_two_of, Matrix.det_fin_two] at *
  calc
    _ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 := by ring
    _ = 1 := by rw [h]; norm_num

/-- A zero gluing entry matches a coordinate circle; otherwise the double
cover has hyperbolic linear monodromy. -/
theorem hyperbolic_trace_iff (A : Mat) (h : A.det = -1) :
    2 < |(returnMatrix A).trace| ↔
      A 0 0 ≠ 0 ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ A 1 1 ≠ 0 := by
  rw [return_entries, Matrix.trace_fin_two_of]
  rw [Matrix.det_fin_two] at h
  have trTest :
      2 < |-(A 0 0 * A 1 1 + A 0 1 * A 1 0) + -(A 0 0 * A 1 1 + A 0 1 * A 1 0)| ↔
      A 0 0 * A 1 1 ≠ 0 ∧ A 0 1 * A 1 0 ≠ 0 := by
    rcases le_or_gt 0
      (-(A 0 0 * A 1 1 + A 0 1 * A 1 0) + -(A 0 0 * A 1 1 + A 0 1 * A 1 0)) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      omega
    · rw [abs_of_neg hneg]
      omega
  rw [trTest, mul_ne_zero_iff, mul_ne_zero_iff]
  tauto

/-- The worked example has negative eigenvalues and absolute trace six. -/
theorem example_return :
    returnMatrix !![1,1;2,1] = !![-3,-2;-4,-3] ∧
      (returnMatrix !![1,1;2,1]).det = 1 ∧ (returnMatrix !![1,1;2,1]).trace = -6 := by
  rw [return_entries]
  norm_num [Matrix.det_fin_two_of, Matrix.trace_fin_two_of]

/-- Squared tangent length in an eigenbasis adapted to the two reversing directions. -/
def solSqLength (L r u v w : ℝ) : ℝ :=
  Real.exp (2 * L * r) * u ^ 2 + Real.exp (-2 * L * r) * v ^ 2 + (L * w) ^ 2

/-- The first face reflection interchanges the eigen-directions and reverses height. -/
theorem mirror_preserves_sol_length (L r u v w : ℝ) :
    solSqLength L (-r) v u (-w) = solSqLength L r u v w := by
  simp [solSqLength, mul_neg, neg_mul]
  ring

/-- One circuit shifts height by minus one and stretches the two eigendirections
by reciprocal factors. Either common eigenvalue sign is allowed. -/
theorem period_preserves_sol_length (L r u v w sign : ℝ) (hs : sign ^ 2 = 1) :
    solSqLength L (r - 1) (sign * Real.exp L * u) (sign * Real.exp (-L) * v) w =
      solSqLength L r u v w := by
  have first : Real.exp (2 * L * (r - 1)) * Real.exp L ^ 2 = Real.exp (2 * L * r) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have second : Real.exp (-2 * L * (r - 1)) * Real.exp (-L) ^ 2 = Real.exp (-2 * L * r) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  unfold solSqLength
  simp only [mul_pow, hs, one_mul]
  rw [← mul_assoc, first, ← mul_assoc, second]

#print axioms faceChange_involutive
#print axioms inverse_products
#print axioms torus_gluing_inverse
#print axioms affine_return
#print axioms return_on_differences
#print axioms return_entries
#print axioms return_det
#print axioms hyperbolic_trace_iff
#print axioms example_return
#print axioms mirror_preserves_sol_length
#print axioms period_preserves_sol_length

end RicciFlow.Geometrization.TorusSemibundleReturn
