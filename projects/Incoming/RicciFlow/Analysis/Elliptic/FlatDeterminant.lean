/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Normalizing a single extra complex direction

In a frame in which the first factor has matrix G, a separated
potential adds a one-dimensional block to G. The dimension factor
is exactly canceled by the normalizing constant for the product.
-/

namespace Matrix

variable {n : ℕ}

/-- Adjoin one orthogonal complex direction of coefficient t. -/
noncomputable def adjoinFlat (G : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  fromBlocks G 0 0 (Matrix.of fun _ _ => (t : ℂ))

/-- The coefficient of the top power, in a frame whose elementary
one-coordinate volume factors are included in the reference measure. -/
noncomputable def topCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) : ℝ :=
  (Fintype.card ι).factorial * G.det.re

/-- A complex Hermitian block of arbitrary rank is allowed here. -/
theorem det_adjoinFlat (G : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (G.adjoinFlat t).det = G.det * t := by
  rw [adjoinFlat, det_fromBlocks_zero₂₁, det_unique (n := Unit)]
  rfl

/-- Before normalization the extra direction contributes a degree
factor n + 1, even if the spatial determinant vanishes. -/
theorem topCoefficient_adjoinFlat (G : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    (G.adjoinFlat t).topCoefficient = (n + 1 : ℝ) * G.topCoefficient * t := by
  simp only [topCoefficient, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, det_adjoinFlat, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- Normalize the top power by (n+1) M. The separated coefficient is
a product with the flat density 1 + k/M, without dividing by det G. -/
theorem normalized_adjoinFlat (G : Matrix (Fin n) (Fin n) ℂ) {M : ℝ} (hm : 0 < M)
    (k : ℝ) :
    (G.adjoinFlat (M + k)).topCoefficient / ((n + 1 : ℝ) * M) =
      G.topCoefficient * (1 + k / M) := by
  rw [topCoefficient_adjoinFlat]
  have hn : (0 : ℝ) < n + 1 := by positivity
  field_simp

end Matrix
