/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orthogonal four-dimensional Ricci decomposition

In a frame whose zeroth vector is the unit normal, the other three vectors span the level.
All tensor norms in this file are sums over ordered pairs of frame vectors.
-/

noncomputable section
open scoped BigOperators
namespace BryantComparison

/-- Trace-free part of the tangential block in a radial orthonormal frame. -/
def levelShear (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let B := A.submatrix Fin.succ Fin.succ
  fun i j => B i j - (if i = j then B.trace / 3 else 0)

/-- The full squared norm is the sum of radial, mixed, tangential trace and shear energies. -/
theorem ricci_block_norm (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsSymm) :
    (∑ i, ∑ j, (A i j) ^ 2) =
      (A 0 0) ^ 2 + 2 * (∑ i : Fin 3, (A 0 i.succ) ^ 2) +
      (A.trace - A 0 0) ^ 2 / 3 + ∑ i, ∑ j, (levelShear A i j) ^ 2 := by
  have hsym (i : Fin 3) : A i.succ 0 = A 0 i.succ := hA.apply 0 i.succ
  simp [levelShear, Matrix.trace, Matrix.diag, Matrix.submatrix_apply, Fin.sum_univ_succ, hsym]
  ring

/-- Sharp four-dimensional norm formula when the normal row is fixed by the scalar gradient. -/
theorem ricci_block_norm_of_scalar_differential
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.IsSymm)
    (p v q : ℝ) (u : Fin 3 → ℝ) (hq : q ≠ 0)
    (hrr : A 0 0 = -(p + v) / 2)
    (hrt : ∀ i : Fin 3, A 0 i.succ = -(u i) / (2 * q)) :
    (∑ i, ∑ j, (A i j) ^ 2) =
      (A.trace ^ 2 + A.trace * (p + v) + (p + v) ^ 2) / 3 +
      (∑ i, (u i) ^ 2) / (2 * q ^ 2) + ∑ i, ∑ j, (levelShear A i j) ^ 2 := by
  have hu : (∑ i : Fin 3, (A 0 i.succ) ^ 2) = (∑ i, (u i) ^ 2) / (2 * q) ^ 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hrt, div_pow, div_eq_mul_inv]; ring
  rw [ricci_block_norm A hA, hrr, hu]
  field_simp
  ring

/-- Four-dimensional Hilbert–Schmidt variance around the scalar part of the tensor. -/
theorem trace_deviation (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ i, ∑ j, (A i j - if i = j then A.trace / 4 else 0) ^ 2) =
      (∑ i, ∑ j, (A i j) ^ 2) - A.trace ^ 2 / 4 := by
  simp [Fin.sum_univ_succ, Matrix.trace, Matrix.diag]
  ring

/-- Equality in the four-dimensional trace inequality forces a multiple of the metric. -/
theorem eq_scalar_of_norm_le (A : Matrix (Fin 4) (Fin 4) ℝ)
    (h : (∑ i, ∑ j, (A i j) ^ 2) ≤ A.trace ^ 2 / 4) (i j : Fin 4) :
    A i j = if i = j then A.trace / 4 else 0 := by
  let D (k l : Fin 4) := (A k l - if k = l then A.trace / 4 else 0) ^ 2
  have hD (k l) : 0 ≤ D k l := sq_nonneg _
  have h₁ : D i j ≤ ∑ l, D i l :=
    Finset.single_le_sum (fun l _ => hD i l) (Finset.mem_univ j)
  have h₂ : (∑ l, D i l) ≤ ∑ k, ∑ l, D k l :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hD k l) (Finset.mem_univ i)
  have h₃ : (∑ k, ∑ l, D k l) ≤ 0 := by
    dsimp [D]
    rw [trace_deviation]
    linarith
  have hs := le_trans h₁ (le_trans h₂ h₃)
  dsimp [D] at hs
  nlinarith only [hs, sq_nonneg (A i j - if i = j then A.trace / 4 else 0)]

/-- The scalar algebra in the comparison equation after the orthogonal decomposition.
Here the radial derivative of the difference is expressed as its quotient by
the squared gradient of the potential. -/
theorem scalar_comparison_expansion (R F p pp v mixed shear : ℝ)
    (hF : (1 - F) * pp + p + (2 / 3) * (F ^ 2 + F * p + p ^ 2) = 0) :
    -2 * ((R ^ 2 + R * (p + v) + (p + v) ^ 2) / 3 + mixed / 2 + shear) -
      ((1 - R) * pp + p) + (2 / 3) * (R + 2 * p) * v -
      (pp - (4 / 3) * F - (2 / 3) * p) * (R - F) =
      -(2 / 3) * (R - F) ^ 2 - (2 / 3) * v ^ 2 - mixed - 2 * shear := by
  linarith only [hF]

end BryantComparison
