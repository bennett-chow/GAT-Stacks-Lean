/-
Copyright (c) 2026 GenericTypeI project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.Linearized.AndersonChow
public import DGExt.Geometry.Flow.RicciFlow.Linearized.LieDerivative
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# General Anderson--Chow Lemma 5 and the parabolic pinching quotient

This file extends `DGExt.Geometry.Flow.RicciFlow.Linearized.AndersonChow` with

* the orthogonal invariance of `matTrace`, `entryInner`, `IsSymm3` and
  `curvatureQuadratic` under conjugation by an orthogonal matrix;
* the exact Anderson--Chow Lemma 5 algebraic inequality for an arbitrary
  symmetric `3 x 3` Ricci matrix (Anderson--Chow, arXiv:math/0211210v1,
  Lemma 5, proved in section 4 of the source);
* the shifted reaction inequality used in the manuscript's Lemma
  `lem:ac-uniform-start` (`paper/generic-type-i.tex:13202--13245`);
* the closed-manifold parabolic maximum principle for the quotient
  `|h|^2 / (R + rho)^2`, stated in terms of the quotient subsolution
  inequality that follows from the evolution identity
  `quotient_evolution_identity`.

The algebraic proof of Lemma 5 follows the source: diagonalize the symmetric
Ricci matrix by the spectral theorem, note that the off-diagonal components of
`h` decouple, and prove positivity of the remaining three-dimensional
quadratic form by the principal-minor criterion.  The determinant of the
`3 x 3` block is estimated by an explicit sum-of-squares identity, avoiding any
appeal to the numerical minimisation argument in the source.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace DifferentialGeometry.RicciFlow.Linearized

/-! ## Orthogonal invariance of the algebraic quantities -/

/-- `entryInner` is the trace of `Aᵀ * B`. -/
theorem entryInner_eq_trace (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    entryInner A B = Matrix.trace (Aᵀ * B) := by
  unfold entryInner Matrix.trace
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ x, A x i * B x i) = (Aᵀ * B) i i
  rw [Matrix.mul_apply]
  simp [Matrix.transpose_apply]

/-- The trace is invariant under conjugation by an orthogonal matrix. -/
theorem matTrace_conj (O A : Matrix (Fin 3) (Fin 3) ℝ) (hO' : O * Oᵀ = 1) :
    matTrace (Oᵀ * A * O) = matTrace A := by
  change Matrix.trace (Oᵀ * A * O) = Matrix.trace A
  rw [Matrix.trace_mul_comm (Oᵀ * A) O]
  rw [← Matrix.mul_assoc]
  rw [hO', Matrix.one_mul]

/-- The entrywise inner product is invariant under simultaneous conjugation by
an orthogonal matrix. -/
theorem entryInner_conj (O A B : Matrix (Fin 3) (Fin 3) ℝ) (hO' : O * Oᵀ = 1) :
    entryInner (Oᵀ * A * O) (Oᵀ * B * O) = entryInner A B := by
  rw [entryInner_eq_trace, entryInner_eq_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  change Matrix.trace (Oᵀ * (Aᵀ * O) * (Oᵀ * B * O)) = Matrix.trace (Aᵀ * B)
  calc
    Matrix.trace (Oᵀ * (Aᵀ * O) * (Oᵀ * B * O))
        = Matrix.trace (Oᵀ * Aᵀ * (O * Oᵀ) * B * O) := by
          congr 1
          noncomm_ring
    _ = Matrix.trace (Oᵀ * Aᵀ * B * O) := by
          rw [show Oᵀ * Aᵀ * (O * Oᵀ) * B * O = Oᵀ * Aᵀ * B * O by
            rw [hO']; noncomm_ring]
    _ = Matrix.trace (Aᵀ * B * (O * Oᵀ)) := by
          rw [Matrix.trace_mul_comm (Oᵀ * Aᵀ * B) O]
          congr 1
          calc
            O * (Oᵀ * Aᵀ * B) = (O * Oᵀ) * (Aᵀ * B) := by noncomm_ring
            _ = Aᵀ * B := by rw [hO', one_mul]
            _ = Aᵀ * B * (O * Oᵀ) := by rw [hO', mul_one]
    _ = Matrix.trace (Aᵀ * B) := by rw [hO', Matrix.mul_one]

/-- The square of a conjugated matrix is the conjugate of the square. -/
theorem mul_conj (O B : Matrix (Fin 3) (Fin 3) ℝ) (hO' : O * Oᵀ = 1) :
    (Oᵀ * B * O) * (Oᵀ * B * O) = Oᵀ * (B * B) * O := by
  calc
    (Oᵀ * B * O) * (Oᵀ * B * O) = Oᵀ * B * (O * Oᵀ) * B * O := by
      noncomm_ring
    _ = Oᵀ * (B * B) * O := by rw [hO', Matrix.mul_one]; noncomm_ring

/-- `curvatureQuadratic` is invariant under simultaneous conjugation by an
orthogonal matrix. -/
theorem curvatureQuadratic_conj (O A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hO' : O * Oᵀ = 1) :
    curvatureQuadratic (Oᵀ * A * O) (Oᵀ * B * O) = curvatureQuadratic A B := by
  unfold curvatureQuadratic
  rw [matTrace_conj O A hO', matTrace_conj O B hO', entryInner_conj O A B hO',
    entryInner_conj O B B hO', mul_conj O B hO', entryInner_conj O A (B * B) hO']

/-- Symmetry is preserved by conjugation with an orthogonal matrix. -/
theorem IsSymm3_conj (O A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsSymm3 A) :
    IsSymm3 (Oᵀ * A * O) := by
  intro i j
  have hA' : Aᵀ = A := by
    ext k l
    exact hA l k
  have htrans : (Oᵀ * A * O)ᵀ = Oᵀ * A * O := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA']
    noncomm_ring
  exact (congr_fun (congr_fun htrans i) j).symm


/-! ## The diagonal Anderson--Chow inequality -/

/-- The symmetric `3 x 3` matrix with diagonal entries `x,y,z` and off-diagonal
entries `a,b,c`. -/
def acSymm3 (x y z a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x, a, b; a, y, c; b, c, z]

/-- The diagonal matrix with diagonal entries `l0,l1,l2`. -/
def acDiag3 (l0 l1 l2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![l0, l1, l2]

/-- The diagonal part of the Anderson--Chow quadratic `|Ric|^2 |h|^2 -
R Rm(h,h)` when `Ric = diag(l0,l1,l2)` and `h` is diagonal.  This is the
three-variable quadratic form whose positivity is the heart of Lemma 5. -/
def acDiagQuadratic (l0 l1 l2 x y z : ℝ) : ℝ :=
  let R := l0 + l1 + l2
  let S2 := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
  S2 * (x ^ 2 + y ^ 2 + z ^ 2) + R * (2 * l0 - R) * y * z +
    R * (2 * l1 - R) * x * z + R * (2 * l2 - R) * x * y

/-- The determinant of the Hessian matrix of `acDiagQuadratic`, written in terms
of the entries of `Ric`. -/
def acDet3 (l0 l1 l2 : ℝ) : ℝ :=
  let R := l0 + l1 + l2
  let S2 := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
  let a0 := R * (2 * l0 - R)
  let a1 := R * (2 * l1 - R)
  let a2 := R * (2 * l2 - R)
  S2 ^ 3 + a0 * a1 * a2 / 4 - S2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) / 4

/-- A sum-of-squares lower bound for the determinant of the diagonal Hessian.
The polynomial is the determinant cleared by `64`; it is nonnegative for all
real `l0,l1,l2`, which is the algebraic core of the determinant estimate in
Anderson--Chow's proof of Lemma 5. -/
theorem acDetAux_nonneg (R d0 d1 : ℝ) :
    0 ≤ (d0 ^ 2 + d1 ^ 2 + (-d0 - d1) ^ 2) ^ 3 +
      (4 / 3) * R ^ 4 * (d0 ^ 2 + d1 ^ 2 + (-d0 - d1) ^ 2) +
      16 * R ^ 3 * (d0 * d1 * (-d0 - d1)) := by
  let D := d0 ^ 2 + d1 ^ 2 + (-d0 - d1) ^ 2
  let E := d0 * d1 * (-d0 - d1)
  have hdisc : D ^ 3 - 54 * E ^ 2 =
      2 * (d0 - d1) ^ 2 * (d1 - (-d0 - d1)) ^ 2 * ((-d0 - d1) - d0) ^ 2 := by
    simp only [D, E]
    ring
  have hD : 0 ≤ D := by
    simp only [D]
    nlinarith [sq_nonneg d0, sq_nonneg d1, sq_nonneg (-d0 - d1)]
  have h2 : 0 ≤ 2 * (d0 - d1) ^ 2 * (d1 - (-d0 - d1)) ^ 2 *
      ((-d0 - d1) - d0) ^ 2 := by
    have h1 : 0 ≤ 2 * (d0 - d1) ^ 2 := by
      nlinarith [sq_nonneg (d0 - d1)]
    have h3 : 0 ≤ (d1 - (-d0 - d1)) ^ 2 := sq_nonneg _
    have h4 : 0 ≤ ((-d0 - d1) - d0) ^ 2 := sq_nonneg _
    exact mul_nonneg (mul_nonneg h1 h3) h4
  have hE2 : 54 * E ^ 2 ≤ D ^ 3 := by
    nlinarith [hdisc, h2]
  let G := D ^ 3 + (4 / 3) * R ^ 4 * D
  have hG : 0 ≤ G := by
    have h1 : 0 ≤ (4 / 3) * R ^ 4 * D := by positivity
    have hD3 : 0 ≤ D ^ 3 := by positivity
    simp only [G]
    nlinarith [hD3, h1]
  have hsq : (16 * R ^ 3 * E) ^ 2 ≤ G ^ 2 := by
    have h1 : (16 * R ^ 3 * E) ^ 2 ≤ (128 / 27) * R ^ 6 * D ^ 3 := by
      have hmul : 256 * R ^ 6 * E ^ 2 ≤ 256 * R ^ 6 * (D ^ 3 / 54) :=
        mul_le_mul_of_nonneg_left (by linarith [hE2]) (by positivity)
      nlinarith [hmul]
    have hG2 : G ^ 2 = D ^ 2 * (D ^ 2 + (4 / 3) * R ^ 4) ^ 2 := by
      simp only [G]
      ring
    have hid : D ^ 2 * (D ^ 2 + (4 / 3) * R ^ 4) ^ 2 -
        (128 / 27) * R ^ 6 * D ^ 3 =
          D ^ 2 * (D - (2 / 3) * R ^ 2) ^ 2 *
            (D ^ 2 + (4 / 3) * R ^ 2 * D + 4 * R ^ 4) := by
      ring
    have hquad : 0 ≤ D ^ 2 + (4 / 3) * R ^ 2 * D + 4 * R ^ 4 := by
      nlinarith [sq_nonneg (D + (2 / 3) * R ^ 2), sq_nonneg R]
    have hnonneg : 0 ≤ D ^ 2 * (D - (2 / 3) * R ^ 2) ^ 2 *
        (D ^ 2 + (4 / 3) * R ^ 2 * D + 4 * R ^ 4) := by
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hquad
    have h2 : (128 / 27) * R ^ 6 * D ^ 3 ≤ G ^ 2 := by
      rw [hG2]
      nlinarith [hid, hnonneg]
    linarith
  have habs : |16 * R ^ 3 * E| ≤ G := abs_le_of_sq_le_sq hsq hG
  have hlow : -G ≤ 16 * R ^ 3 * E := (abs_le.1 habs).1
  have hF : 0 ≤ D ^ 3 + (4 / 3) * R ^ 4 * D + 16 * R ^ 3 * E := by
    have : 0 ≤ G + 16 * R ^ 3 * E := by linarith
    simpa only [G] using this
  simpa only [D, E] using hF

/-- The determinant of the diagonal Hessian is nonnegative. -/
theorem acDet3_nonneg (l0 l1 l2 : ℝ) : 0 ≤ acDet3 l0 l1 l2 := by
  let R := l0 + l1 + l2
  let d0 := 2 * l0 - 2 * R / 3
  let d1 := 2 * l1 - 2 * R / 3
  have hdet : 64 * acDet3 l0 l1 l2 =
      (d0 ^ 2 + d1 ^ 2 + (-d0 - d1) ^ 2) ^ 3 +
        (4 / 3) * R ^ 4 * (d0 ^ 2 + d1 ^ 2 + (-d0 - d1) ^ 2) +
        16 * R ^ 3 * (d0 * d1 * (-d0 - d1)) := by
    simp only [acDet3, R, d0, d1]
    ring
  have hF := acDetAux_nonneg R d0 d1
  nlinarith [hdet, hF]

/-- A two-by-two quadratic form with nonnegative diagonal entries and
nonnegative determinant is nonnegative. -/
theorem two_by_two_nonneg {A B C y z : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 ≤ A * B - C ^ 2 / 4) : 0 ≤ A * y ^ 2 + C * y * z + B * z ^ 2 := by
  by_cases hA0 : A = 0
  · have hC : C = 0 := by nlinarith [hAB, hA0, sq_nonneg C]
    subst C
    subst A
    simp only [zero_mul, zero_add]
    exact mul_nonneg hB (sq_nonneg z)
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hid : A * (A * y ^ 2 + C * y * z + B * z ^ 2) =
        (A * y + C / 2 * z) ^ 2 + (A * B - C ^ 2 / 4) * z ^ 2 := by ring
    have hnonneg : 0 ≤ A * (A * y ^ 2 + C * y * z + B * z ^ 2) := by
      rw [hid]
      positivity
    nlinarith [hApos, hnonneg]

/-- Positivity of the diagonal part of the Anderson--Chow quadratic, for
arbitrary real `l0,l1,l2` with nonzero squared norm.  The proof is the
principal-minor argument: the `2 x 2` minors are sums of squares and the
determinant is `acDet3_nonneg`. -/
theorem acDiagQuadratic_nonneg (l0 l1 l2 x y z : ℝ)
    (hS2 : 0 < l0 ^ 2 + l1 ^ 2 + l2 ^ 2) :
    0 ≤ acDiagQuadratic l0 l1 l2 x y z := by
  let R := l0 + l1 + l2
  let S2 := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
  let a0 := R * (2 * l0 - R)
  let a1 := R * (2 * l1 - R)
  let a2 := R * (2 * l2 - R)
  let P := S2 * x + a2 / 2 * y + a1 / 2 * z
  let A := S2 ^ 2 - a2 ^ 2 / 4
  let B := S2 ^ 2 - a1 ^ 2 / 4
  let C := S2 * a0 - a1 * a2 / 2
  have hS2' : 0 ≤ S2 := le_of_lt hS2
  have hdecomp : S2 * acDiagQuadratic l0 l1 l2 x y z =
      P ^ 2 + A * y ^ 2 + C * y * z + B * z ^ 2 := by
    simp only [acDiagQuadratic, R, S2, a0, a1, a2, P, A, B, C]
    ring
  have hA : 0 ≤ A := by
    have hfac : 4 * A = (3 * l2 ^ 2 + (l0 - l1) ^ 2) *
        (l2 ^ 2 + 2 * l0 ^ 2 + 2 * l1 ^ 2 + (l0 + l1) ^ 2) := by
      simp only [A, S2, a2, R]
      ring
    have h1 : 0 ≤ 3 * l2 ^ 2 + (l0 - l1) ^ 2 := by
      nlinarith [sq_nonneg l2, sq_nonneg (l0 - l1)]
    have h2 : 0 ≤ l2 ^ 2 + 2 * l0 ^ 2 + 2 * l1 ^ 2 + (l0 + l1) ^ 2 := by
      positivity
    nlinarith [hfac, h1, h2]
  have hB : 0 ≤ B := by
    have hfac : 4 * B = (3 * l1 ^ 2 + (l0 - l2) ^ 2) *
        (l1 ^ 2 + 2 * l0 ^ 2 + 2 * l2 ^ 2 + (l0 + l2) ^ 2) := by
      simp only [B, S2, a1, R]
      ring
    have h1 : 0 ≤ 3 * l1 ^ 2 + (l0 - l2) ^ 2 := by
      nlinarith [sq_nonneg l1, sq_nonneg (l0 - l2)]
    have h2 : 0 ≤ l1 ^ 2 + 2 * l0 ^ 2 + 2 * l2 ^ 2 + (l0 + l2) ^ 2 := by
      positivity
    nlinarith [hfac, h1, h2]
  have hAB : 0 ≤ A * B - C ^ 2 / 4 := by
    have hdet : A * B - C ^ 2 / 4 = S2 * acDet3 l0 l1 l2 := by
      simp only [A, B, C, S2, a0, a1, a2, R, acDet3]
      ring
    rw [hdet]
    exact mul_nonneg hS2' (acDet3_nonneg l0 l1 l2)
  have h2x2 := two_by_two_nonneg hA hB hAB (y := y) (z := z)
  have hsum : 0 ≤ P ^ 2 + (A * y ^ 2 + C * y * z + B * z ^ 2) := by
    positivity
  nlinarith [hdecomp, hsum, hS2]

/-- The full quadratic `|Ric|^2 |h|^2 - R Rm(h,h)` for diagonal Ricci and a
symmetric `h`, in the six variables of `acSymm3`. -/
def acFullQuadratic (l0 l1 l2 x y z a b c : ℝ) : ℝ :=
  entryInner (acDiag3 l0 l1 l2) (acDiag3 l0 l1 l2) *
      entryInner (acSymm3 x y z a b c) (acSymm3 x y z a b c) -
    matTrace (acDiag3 l0 l1 l2) *
      curvatureQuadratic (acDiag3 l0 l1 l2) (acSymm3 x y z a b c)

/-- Anderson--Chow Lemma 5 in the diagonal Ricci case.  The off-diagonal
components of `h` decouple with nonnegative coefficients, and the diagonal
three-dimensional form is nonnegative by `acDiagQuadratic_nonneg`. -/
theorem acFullQuadratic_nonneg (l0 l1 l2 x y z a b c : ℝ)
    (hS2 : 0 < l0 ^ 2 + l1 ^ 2 + l2 ^ 2) :
    0 ≤ acFullQuadratic l0 l1 l2 x y z a b c := by
  let R := l0 + l1 + l2
  let S2 := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
  let a0 := R * (2 * l0 - R)
  let a1 := R * (2 * l1 - R)
  let a2 := R * (2 * l2 - R)
  have hdecomp : acFullQuadratic l0 l1 l2 x y z a b c =
      acDiagQuadratic l0 l1 l2 x y z +
        (2 * S2 - a2) * a ^ 2 + (2 * S2 - a1) * b ^ 2 +
          (2 * S2 - a0) * c ^ 2 := by
    simp [acFullQuadratic, acDiagQuadratic, acDiag3, acSymm3, entryInner, matTrace,
      curvatureQuadratic, Matrix.mul_apply, Fin.sum_univ_three, R, S2, a0, a1, a2]
    ring
  have hd : 0 ≤ acDiagQuadratic l0 l1 l2 x y z :=
    acDiagQuadratic_nonneg l0 l1 l2 x y z hS2
  have hca : 0 ≤ 2 * S2 - a2 := by
    have hfac : 2 * S2 - a2 = (l0 + l1) ^ 2 + 2 * l0 ^ 2 + 2 * l1 ^ 2 + l2 ^ 2 := by
      simp only [S2, a2, R]
      ring
    rw [hfac]
    positivity
  have hcb : 0 ≤ 2 * S2 - a1 := by
    have hfac : 2 * S2 - a1 = (l0 + l2) ^ 2 + 2 * l0 ^ 2 + 2 * l2 ^ 2 + l1 ^ 2 := by
      simp only [S2, a1, R]
      ring
    rw [hfac]
    positivity
  have hcc : 0 ≤ 2 * S2 - a0 := by
    have hfac : 2 * S2 - a0 = (l1 + l2) ^ 2 + 2 * l1 ^ 2 + 2 * l2 ^ 2 + l0 ^ 2 := by
      simp only [S2, a0, R]
      ring
    rw [hfac]
    positivity
  have h1 : 0 ≤ (2 * S2 - a2) * a ^ 2 := mul_nonneg hca (sq_nonneg a)
  have h2 : 0 ≤ (2 * S2 - a1) * b ^ 2 := mul_nonneg hcb (sq_nonneg b)
  have h3 : 0 ≤ (2 * S2 - a0) * c ^ 2 := mul_nonneg hcc (sq_nonneg c)
  rw [hdecomp]
  nlinarith [hd, h1, h2, h3]

/-! ## From the diagonal case to the general symmetric matrix -/

/-- Every symmetric `3 x 3` matrix is of the form `acSymm3` with its six
independent entries. -/
theorem acSymm3_eq_of_isSymm3 (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : IsSymm3 h) :
    h = acSymm3 (h 0 0) (h 1 1) (h 2 2) (h 0 1) (h 0 2) (h 1 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [acSymm3, hh 1 0, hh 2 0, hh 2 1]

/-- Anderson--Chow Lemma 5 for a diagonal Ricci matrix and an arbitrary
symmetric `h`. -/
theorem andersonChow_ineq_diagonal (l0 l1 l2 : ℝ)
    (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : IsSymm3 h)
    (hS2 : 0 < l0 ^ 2 + l1 ^ 2 + l2 ^ 2) :
    0 ≤ entryInner (acDiag3 l0 l1 l2) (acDiag3 l0 l1 l2) * entryInner h h -
      matTrace (acDiag3 l0 l1 l2) * curvatureQuadratic (acDiag3 l0 l1 l2) h := by
  rw [acSymm3_eq_of_isSymm3 h hh]
  exact acFullQuadratic_nonneg l0 l1 l2 (h 0 0) (h 1 1) (h 2 2)
    (h 0 1) (h 0 2) (h 1 2) hS2

/-- Every real symmetric `3 x 3` matrix is diagonalized by an orthogonal
matrix: `Oᵀ * A * O = diagonal lam` with `Oᵀ * O = O * Oᵀ = 1`. -/
theorem exists_orthogonal_diagonalization (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsSymm3 A) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (lam : Fin 3 → ℝ),
      Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ Oᵀ * A * O = diagonal lam := by
  have hHerm : A.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    exact hA j i
  let U : Matrix (Fin 3) (Fin 3) ℝ := hHerm.eigenvectorUnitary
  let lam : Fin 3 → ℝ := hHerm.eigenvalues
  have h1 : Uᵀ * U = 1 := by
    have h := hHerm.eigenvectorUnitary.prop.1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [U] using h
  have h2 : U * Uᵀ = 1 := by
    have h := hHerm.eigenvectorUnitary.prop.2
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa [U] using h
  have hD : (diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) :
      Matrix (Fin 3) (Fin 3) ℝ) = diagonal lam := by
    ext i j
    by_cases hij : i = j <;> simp [hij, lam]
  refine ⟨U, lam, h1, h2, ?_⟩
  have hspec := hHerm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  change Uᵀ * A * U = diagonal lam
  rw [hspec]
  rw [show (↑hHerm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) = U from rfl]
  rw [hD]
  rw [show Uᵀ * (U * diagonal lam * Uᵀ) * U =
      (Uᵀ * U) * diagonal lam * (Uᵀ * U) by noncomm_ring]
  rw [h1, one_mul, mul_one]

/-- **General Anderson--Chow Lemma 5.**  For every symmetric `3 x 3` Ricci
matrix and every symmetric `3 x 3` matrix `h`,
`|Ric|^2 |h|^2 - (tr Ric) Rm(h,h) >= 0`.  No sign hypothesis is needed; this
is the exact inequality of Anderson--Chow (arXiv:math/0211210v1, Lemma 5). -/
theorem andersonChow_algebraic_ineq (Ric h : Matrix (Fin 3) (Fin 3) ℝ)
    (hRic : IsSymm3 Ric) (hh : IsSymm3 h) :
    0 ≤ entryInner Ric Ric * entryInner h h -
      matTrace Ric * curvatureQuadratic Ric h := by
  obtain ⟨O, lam, hO, hO', hdiag⟩ := exists_orthogonal_diagonalization Ric hRic
  let Ric' : Matrix (Fin 3) (Fin 3) ℝ := Oᵀ * Ric * O
  let h' : Matrix (Fin 3) (Fin 3) ℝ := Oᵀ * h * O
  have hRic' : Ric' = diagonal lam := hdiag
  have hh' : IsSymm3 h' := IsSymm3_conj O h hh
  have htrace : matTrace Ric = matTrace Ric' := (matTrace_conj O Ric hO').symm
  have hinner : entryInner Ric Ric = entryInner Ric' Ric' :=
    (entryInner_conj O Ric Ric hO').symm
  have hinnerh : entryInner h h = entryInner h' h' :=
    (entryInner_conj O h h hO').symm
  have hQ : curvatureQuadratic Ric h = curvatureQuadratic Ric' h' :=
    (curvatureQuadratic_conj O Ric h hO').symm
  by_cases hS2 : 0 < lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2
  · have hdiagI := andersonChow_ineq_diagonal (lam 0) (lam 1) (lam 2) h' hh' hS2
    have hdiag3 : (diagonal lam : Matrix (Fin 3) (Fin 3) ℝ) =
        acDiag3 (lam 0) (lam 1) (lam 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [acDiag3]
    rw [← hdiag3] at hdiagI
    simpa [hRic', hinner, hinnerh, htrace, hQ] using hdiagI
  · have h0 : lam 0 = 0 := by nlinarith [sq_nonneg (lam 0), sq_nonneg (lam 1), sq_nonneg (lam 2)]
    have h1 : lam 1 = 0 := by nlinarith [sq_nonneg (lam 0), sq_nonneg (lam 1), sq_nonneg (lam 2)]
    have h2 : lam 2 = 0 := by nlinarith [sq_nonneg (lam 0), sq_nonneg (lam 1), sq_nonneg (lam 2)]
    have hRiczero : Ric' = 0 := by
      rw [hRic']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]
    have hzero : entryInner Ric Ric * entryInner h h -
        matTrace Ric * curvatureQuadratic Ric h = 0 := by
      rw [hinner, hinnerh, htrace, hQ, hRiczero]
      simp [entryInner, matTrace, curvatureQuadratic]
    rw [hzero]

lemma acAbs_le_sqrt_sq_sum (l0 l1 l2 : ℝ) :
    |l0| ≤ Real.sqrt (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) := by
  have hM2 : (Real.sqrt (l0 ^ 2 + l1 ^ 2 + l2 ^ 2)) ^ 2 =
      l0 ^ 2 + l1 ^ 2 + l2 ^ 2 := by
    rw [Real.sq_sqrt]
    positivity
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg l1, sq_nonneg l2, hM2]

lemma acAbs_sum_three_le (a b c : ℝ) :
    |a + b + c| ≤ 3 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  have ha : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := acAbs_le_sqrt_sq_sum a b c
  have hb : |b| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [show a ^ 2 + b ^ 2 + c ^ 2 = b ^ 2 + a ^ 2 + c ^ 2 by ring]
    exact acAbs_le_sqrt_sq_sum b a c
  have hc : |c| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    rw [show a ^ 2 + b ^ 2 + c ^ 2 = c ^ 2 + a ^ 2 + b ^ 2 by ring]
    exact acAbs_le_sqrt_sq_sum c a b
  have hsum : |a + b + c| ≤ |a| + |b| + |c| := by
    calc
      |a + b + c| = |(a + b) + c| := by ring_nf
      _ ≤ |a + b| + |c| := abs_add_le _ _
      _ ≤ |a| + |b| + |c| := by linarith [abs_add_le a b]
  have hM : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := Real.sqrt_nonneg _
  linarith

lemma acAbs_mul_le_half (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]

lemma acCurvatureQuadratic_diag_eq (l0 l1 l2 x y z a b c : ℝ) :
    curvatureQuadratic (acDiag3 l0 l1 l2) (acSymm3 x y z a b c) =
      (l0 + l1 - l2) * x * y + (l0 + l2 - l1) * x * z +
        (l1 + l2 - l0) * y * z +
        (l2 - l0 - l1) * a ^ 2 + (l1 - l0 - l2) * b ^ 2 +
          (l0 - l1 - l2) * c ^ 2 := by
  simp [curvatureQuadratic, acDiag3, acSymm3, entryInner, matTrace, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

lemma acCurvatureQuadratic_diag_le (l0 l1 l2 x y z a b c : ℝ) :
    curvatureQuadratic (acDiag3 l0 l1 l2) (acSymm3 x y z a b c) ≤
      3 * Real.sqrt (l0 ^ 2 + l1 ^ 2 + l2 ^ 2) *
        (x ^ 2 + y ^ 2 + z ^ 2 + 2 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2) := by
  let M := Real.sqrt (l0 ^ 2 + l1 ^ 2 + l2 ^ 2)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hxy_coef : |l0 + l1 - l2| ≤ 3 * M := by
    have := acAbs_sum_three_le l0 l1 (-l2)
    simpa [M, sub_eq_add_neg] using this
  have hxz_coef : |l0 + l2 - l1| ≤ 3 * M := by
    have := acAbs_sum_three_le l0 l2 (-l1)
    rw [show l0 ^ 2 + l2 ^ 2 + (-l1) ^ 2 = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 by ring] at this
    simpa [M, sub_eq_add_neg] using this
  have hyz_coef : |l1 + l2 - l0| ≤ 3 * M := by
    have := acAbs_sum_three_le l1 l2 (-l0)
    rw [show l1 ^ 2 + l2 ^ 2 + (-l0) ^ 2 = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 by ring] at this
    simpa [M, sub_eq_add_neg] using this
  have ha_coef : |l2 - l0 - l1| ≤ 3 * M := by
    have := acAbs_sum_three_le l2 (-l0) (-l1)
    rw [show l2 ^ 2 + (-l0) ^ 2 + (-l1) ^ 2 = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 by ring] at this
    simpa [M, sub_eq_add_neg] using this
  have hb_coef : |l1 - l0 - l2| ≤ 3 * M := by
    have := acAbs_sum_three_le l1 (-l0) (-l2)
    rw [show l1 ^ 2 + (-l0) ^ 2 + (-l2) ^ 2 = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 by ring] at this
    simpa [M, sub_eq_add_neg] using this
  have hc_coef : |l0 - l1 - l2| ≤ 3 * M := by
    have := acAbs_sum_three_le l0 (-l1) (-l2)
    rw [show l0 ^ 2 + (-l1) ^ 2 + (-l2) ^ 2 = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 by ring] at this
    simpa [M, sub_eq_add_neg] using this
  have hxy : (l0 + l1 - l2) * x * y ≤ (3 * M / 2) * (x ^ 2 + y ^ 2) := by
    calc
      (l0 + l1 - l2) * x * y ≤ |(l0 + l1 - l2) * x * y| := le_abs_self _
      _ = |l0 + l1 - l2| * |x| * |y| := by rw [abs_mul, abs_mul]
      _ = |l0 + l1 - l2| * |x * y| := by rw [abs_mul x y]; ring
      _ ≤ (3 * M) * ((x ^ 2 + y ^ 2) / 2) := by
        exact mul_le_mul hxy_coef (acAbs_mul_le_half x y) (abs_nonneg _) (by positivity)
      _ = (3 * M / 2) * (x ^ 2 + y ^ 2) := by ring
  have hxz : (l0 + l2 - l1) * x * z ≤ (3 * M / 2) * (x ^ 2 + z ^ 2) := by
    calc
      (l0 + l2 - l1) * x * z ≤ |(l0 + l2 - l1) * x * z| := le_abs_self _
      _ = |l0 + l2 - l1| * |x| * |z| := by rw [abs_mul, abs_mul]
      _ = |l0 + l2 - l1| * |x * z| := by rw [abs_mul x z]; ring
      _ ≤ (3 * M) * ((x ^ 2 + z ^ 2) / 2) := by
        exact mul_le_mul hxz_coef (acAbs_mul_le_half x z) (abs_nonneg _) (by positivity)
      _ = (3 * M / 2) * (x ^ 2 + z ^ 2) := by ring
  have hyz : (l1 + l2 - l0) * y * z ≤ (3 * M / 2) * (y ^ 2 + z ^ 2) := by
    calc
      (l1 + l2 - l0) * y * z ≤ |(l1 + l2 - l0) * y * z| := le_abs_self _
      _ = |l1 + l2 - l0| * |y| * |z| := by rw [abs_mul, abs_mul]
      _ = |l1 + l2 - l0| * |y * z| := by rw [abs_mul y z]; ring
      _ ≤ (3 * M) * ((y ^ 2 + z ^ 2) / 2) := by
        exact mul_le_mul hyz_coef (acAbs_mul_le_half y z) (abs_nonneg _) (by positivity)
      _ = (3 * M / 2) * (y ^ 2 + z ^ 2) := by ring
  have ha : (l2 - l0 - l1) * a ^ 2 ≤ 3 * M * a ^ 2 := by
    calc
      (l2 - l0 - l1) * a ^ 2 ≤ |(l2 - l0 - l1) * a ^ 2| := le_abs_self _
      _ = |l2 - l0 - l1| * a ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      _ ≤ (3 * M) * a ^ 2 := mul_le_mul_of_nonneg_right ha_coef (sq_nonneg a)
  have hb : (l1 - l0 - l2) * b ^ 2 ≤ 3 * M * b ^ 2 := by
    calc
      (l1 - l0 - l2) * b ^ 2 ≤ |(l1 - l0 - l2) * b ^ 2| := le_abs_self _
      _ = |l1 - l0 - l2| * b ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
      _ ≤ (3 * M) * b ^ 2 := mul_le_mul_of_nonneg_right hb_coef (sq_nonneg b)
  have hc : (l0 - l1 - l2) * c ^ 2 ≤ 3 * M * c ^ 2 := by
    calc
      (l0 - l1 - l2) * c ^ 2 ≤ |(l0 - l1 - l2) * c ^ 2| := le_abs_self _
      _ = |l0 - l1 - l2| * c ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
      _ ≤ (3 * M) * c ^ 2 := mul_le_mul_of_nonneg_right hc_coef (sq_nonneg c)
  rw [acCurvatureQuadratic_diag_eq]
  nlinarith [hxy, hxz, hyz, ha, hb, hc, sq_nonneg a, sq_nonneg b, sq_nonneg c]


lemma curvatureQuadratic_le_sqrt_entryInner (Ric h : Matrix (Fin 3) (Fin 3) ℝ)
    (hRic : IsSymm3 Ric) (hh : IsSymm3 h) :
    curvatureQuadratic Ric h ≤
      3 * Real.sqrt (entryInner Ric Ric) * entryInner h h := by
  obtain ⟨O, lam, hO, hO', hdiag⟩ := exists_orthogonal_diagonalization Ric hRic
  let Ric' : Matrix (Fin 3) (Fin 3) ℝ := Oᵀ * Ric * O
  let h' : Matrix (Fin 3) (Fin 3) ℝ := Oᵀ * h * O
  have hRic' : Ric' = diagonal lam := hdiag
  have hh' : IsSymm3 h' := IsSymm3_conj O h hh
  have hinner : entryInner Ric Ric = entryInner Ric' Ric' :=
    (entryInner_conj O Ric Ric hO').symm
  have hinnerD : entryInner Ric Ric = entryInner (diagonal lam) (diagonal lam) := by
    rw [hinner, hRic']
  have hinnerh : entryInner h h = entryInner h' h' :=
    (entryInner_conj O h h hO').symm
  have hQ : curvatureQuadratic Ric h = curvatureQuadratic Ric' h' :=
    (curvatureQuadratic_conj O Ric h hO').symm
  have hdiag3 : (diagonal lam : Matrix (Fin 3) (Fin 3) ℝ) =
      acDiag3 (lam 0) (lam 1) (lam 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [acDiag3]
  have hsymm : h' = acSymm3 (h' 0 0) (h' 1 1) (h' 2 2) (h' 0 1) (h' 0 2) (h' 1 2) :=
    acSymm3_eq_of_isSymm3 h' hh'
  have hinnerRic : entryInner (acDiag3 (lam 0) (lam 1) (lam 2))
      (acDiag3 (lam 0) (lam 1) (lam 2)) =
      lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
    simp [acDiag3, entryInner, Fin.sum_univ_three]
    ring
  have hinnerRicD : entryInner (diagonal lam) (diagonal lam) =
      lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
    rw [hdiag3]
    exact hinnerRic
  have hinnerh' : entryInner h' h' =
      h' 0 0 ^ 2 + h' 1 1 ^ 2 + h' 2 2 ^ 2 +
        2 * h' 0 1 ^ 2 + 2 * h' 0 2 ^ 2 + 2 * h' 1 2 ^ 2 := by
    rw [hsymm]
    simp [acSymm3, entryInner, Fin.sum_univ_three]
    ring
  have hbound := acCurvatureQuadratic_diag_le (lam 0) (lam 1) (lam 2)
    (h' 0 0) (h' 1 1) (h' 2 2) (h' 0 1) (h' 0 2) (h' 1 2)
  rw [← hdiag3, ← hRic', ← hsymm] at hbound
  rw [← hinnerRicD, ← hinnerh'] at hbound
  rw [hQ, hinnerD, hinnerh]
  exact hbound


/-- In three dimensions the squared Riemann norm of the curvature reconstructed
from `Ric` is `4 |Ric|^2 - (tr Ric)^2`.  Consequently the bound
`|Rm|^2 <= (C0 d)^2` implies `|Ric| <= C0 d`.  This is the matrix-level form of
the passage from the packet's `|Rm| <= C0 d` hypothesis to the `|Ric|` norm
hypothesis used by `andersonChow_shifted_reaction`. -/
theorem acRicciNorm_le_of_rmNorm_sq_le (Ric : Matrix (Fin 3) (Fin 3) ℝ)
    (hRic : IsSymm3 Ric) (C0 d : ℝ) (hd : 0 < d) (hC0 : 0 ≤ C0)
    (hRm : 4 * entryInner Ric Ric - matTrace Ric ^ 2 ≤ (C0 * d) ^ 2) :
    Real.sqrt (entryInner Ric Ric) ≤ C0 * d := by
  have hS2 : 0 ≤ entryInner Ric Ric := entryInner_self_nonneg Ric
  have htrace_sq : matTrace Ric ^ 2 ≤ 3 * entryInner Ric Ric := by
    have h01 := hRic 0 1
    have h02 := hRic 0 2
    have h12 := hRic 1 2
    unfold matTrace entryInner
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (Ric 0 0), sq_nonneg (Ric 1 1), sq_nonneg (Ric 2 2),
      sq_nonneg (Ric 0 1), sq_nonneg (Ric 0 2), sq_nonneg (Ric 1 2),
      sq_nonneg (Ric 0 0 - Ric 1 1), sq_nonneg (Ric 0 0 - Ric 2 2),
      sq_nonneg (Ric 1 1 - Ric 2 2)]
  have hS2le : entryInner Ric Ric ≤ (C0 * d) ^ 2 := by
    nlinarith [hRm, htrace_sq]
  have hCd : 0 ≤ C0 * d := mul_nonneg hC0 (le_of_lt hd)
  calc
    Real.sqrt (entryInner Ric Ric) ≤ Real.sqrt ((C0 * d) ^ 2) :=
      Real.sqrt_le_sqrt hS2le
    _ = C0 * d := Real.sqrt_sq hCd

/-- The shifted reaction inequality of Anderson--Chow used in the manuscript's
Lemma `lem:ac-uniform-start` (`paper/generic-type-i.tex:13202--13245`).
With `d = tr Ric + rho > 0`, `rho >= 0`, `u = |h|^2`,
`Q = curvatureQuadratic Ric h`, and the norm bound
`sqrt (entryInner Ric Ric) <= C0 d` (the matrix form of `|Ric| <= C0 d`),
it proves
`4 Q / d^2 - 4 u |Ric|^2 / d^3 <= 12 C0 rho u / d^2`. -/
theorem andersonChow_shifted_reaction (Ric h : Matrix (Fin 3) (Fin 3) ℝ)
    (hRic : IsSymm3 Ric) (hh : IsSymm3 h)
    (rho C0 : ℝ) (hrho : 0 ≤ rho) (hd : 0 < matTrace Ric + rho)
    (hRicNorm : Real.sqrt (entryInner Ric Ric) ≤
      C0 * (matTrace Ric + rho)) :
    4 * curvatureQuadratic Ric h / (matTrace Ric + rho) ^ 2 -
        4 * entryInner Ric Ric * entryInner h h / (matTrace Ric + rho) ^ 3 ≤
      12 * C0 * rho * (entryInner h h / (matTrace Ric + rho) ^ 2) := by
  have hC0 : 0 ≤ C0 := by
    have hsqrt : 0 ≤ Real.sqrt (entryInner Ric Ric) := Real.sqrt_nonneg _
    nlinarith [hRicNorm, hd, hsqrt]
  have hu : 0 ≤ entryInner h h := entryInner_self_nonneg h
  have hQ : curvatureQuadratic Ric h ≤
      (3 * C0) * (matTrace Ric + rho) * entryInner h h := by
    have hbase := curvatureQuadratic_le_sqrt_entryInner Ric h hRic hh
    have hmul : Real.sqrt (entryInner Ric Ric) * entryInner h h ≤
        (C0 * (matTrace Ric + rho)) * entryInner h h :=
      mul_le_mul_of_nonneg_right hRicNorm hu
    nlinarith [hbase, hmul]
  have hAC : 0 ≤ entryInner h h * entryInner Ric Ric - matTrace Ric *
      curvatureQuadratic Ric h := by
    have h := andersonChow_algebraic_ineq Ric h hRic hh
    nlinarith
  have hbound := quotient_reaction_bound (entryInner h h) (matTrace Ric + rho)
    (curvatureQuadratic Ric h) (entryInner Ric Ric) (matTrace Ric) rho (3 * C0)
    hd hrho (by ring) hAC hQ
  have hrewrite : 4 * curvatureQuadratic Ric h / (matTrace Ric + rho) ^ 2 -
      4 * entryInner Ric Ric * entryInner h h / (matTrace Ric + rho) ^ 3 =
      4 / (matTrace Ric + rho) ^ 3 *
        ((matTrace Ric + rho) * curvatureQuadratic Ric h -
          entryInner h h * entryInner Ric Ric) := by
    field_simp [ne_of_gt hd]
  rw [hrewrite]
  calc
    4 / (matTrace Ric + rho) ^ 3 *
        ((matTrace Ric + rho) * curvatureQuadratic Ric h -
          entryInner h h * entryInner Ric Ric) ≤
        4 * (3 * C0) * rho * (entryInner h h / (matTrace Ric + rho) ^ 2) := hbound
    _ = 12 * C0 * rho * (entryInner h h / (matTrace Ric + rho) ^ 2) := by ring

/-! ## The manifold-level parabolic pinching theorem -/

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle

section ManifoldPinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
  [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
variable {D : RealTimeInterval}

/-- The metric-connection family of a Ricci flow, with the Levi-Civita
connection of the evolving metric. -/
def ricciFlowConnectionFamily (S : SolutionOn (I := I) (M := M) D) :
    MetricConnectionFamily (I := I) (M := M) ℝ where
  metric := fun t => S.base.metric t
  connection := fun t => leviCivitaConnection (I := I) (S.base.metric t)
  metricCompatible := fun t =>
    leviCivitaConnection_isMetricCompatible (I := I) (S.base.metric t)

/-- The pointwise norm `|A|` of a symmetric `(0,2)` tensor field. -/
noncomputable def tensorNormAt (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := I) (M := M) g x 2 (A x))

/-- The squared pointwise norm `|A|^2` of a symmetric `(0,2)` tensor field. -/
noncomputable def tensorNormSqAt (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (x : M) : ℝ :=
  normSq0S (I := I) (M := M) g x 2 (A x)

/-- The Anderson--Chow scalar curvature `R = -metricScalarAt`, i.e. the
negative of DGprod's `scalar` (see `andersonChow_pointwise_manifold_metric` in
`AndersonChow.lean`). -/
noncomputable def ricciScalarAt (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (x : M) : ℝ :=
  -S.scalar t x

/-- The Anderson--Chow quotient `|A(t,x)| / (R(t,x) + rho)`, with
`R = ricciScalarAt S` in the Anderson--Chow sign convention. -/
noncomputable def quotientAt (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (rho t : ℝ) (x : M) : ℝ :=
  tensorNormAt (I := I) (M := M) (S.base.metric t) (A t) x /
    (ricciScalarAt (I := I) (M := M) S t x + rho)

/-- The squared Anderson--Chow quotient `|A(t,x)|^2 / (R(t,x) + rho)^2`.
This is the quantity for which `quotient_evolution_identity` and
`quotient_evolution_inequality` are stated. -/
noncomputable def quotientSqAt (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (rho t : ℝ) (x : M) : ℝ :=
  tensorNormSqAt (I := I) (M := M) (S.base.metric t) (A t) x /
    (ricciScalarAt (I := I) (M := M) S t x + rho) ^ 2

/-- The supremum of the squared Anderson--Chow quotient. -/
noncomputable def quotientSqSup (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (rho t : ℝ) : ℝ :=
  sSup (Set.range (fun x : M => quotientSqAt (I := I) (M := M) S A rho t x))

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The squared quotient is the square of the quotient, when the denominator
is positive. -/
lemma quotientSqAt_eq_sq_quotientAt
    (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (rho t : ℝ) (x : M) :
    quotientSqAt (I := I) (M := M) S A rho t x =
      quotientAt (I := I) (M := M) S A rho t x ^ 2 := by
  unfold quotientSqAt quotientAt tensorNormSqAt tensorNormAt
  rw [div_pow, Real.sq_sqrt (normSq0S_nonneg (I := I) (M := M)
    (S.base.metric t) x 2 (A t x))]

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- Pointwise passage from a squared-quotient bound to the unsquared quotient:
if `q(t)^2 <= exp (2 C rho (t-t0)) q(t0)^2` and `q(t0) <= K`, then
`q(t) <= exp (C rho (t-t0)) K`. -/
lemma quotientAt_le_exp_of_quotientSqAt_le
    (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (rho C t t₀ : ℝ) (x : M) (K : ℝ)
    (hpos : 0 < ricciScalarAt (I := I) (M := M) S t x + rho)
    (hpos0 : 0 < ricciScalarAt (I := I) (M := M) S t₀ x + rho)
    (hK : quotientAt (I := I) (M := M) S A rho t₀ x ≤ K) (hK0 : 0 ≤ K)
    (hsq : quotientSqAt (I := I) (M := M) S A rho t x ≤
      Real.exp (2 * C * rho * (t - t₀)) *
        quotientSqAt (I := I) (M := M) S A rho t₀ x) :
    quotientAt (I := I) (M := M) S A rho t x ≤
      Real.exp (C * rho * (t - t₀)) * K := by
  have hq : 0 ≤ quotientAt (I := I) (M := M) S A rho t x :=
    div_nonneg (Real.sqrt_nonneg _) (le_of_lt hpos)
  have hq0 : 0 ≤ quotientAt (I := I) (M := M) S A rho t₀ x :=
    div_nonneg (Real.sqrt_nonneg _) (le_of_lt hpos0)
  have hsq' : quotientAt (I := I) (M := M) S A rho t x ^ 2 ≤
      Real.exp (2 * C * rho * (t - t₀)) *
        quotientAt (I := I) (M := M) S A rho t₀ x ^ 2 := by
    rw [← quotientSqAt_eq_sq_quotientAt (I := I) (M := M) S A rho t x,
      ← quotientSqAt_eq_sq_quotientAt (I := I) (M := M) S A rho t₀ x]
    exact hsq
  have hKsq : quotientAt (I := I) (M := M) S A rho t₀ x ^ 2 ≤ K ^ 2 := by
    nlinarith [hq0, hK, hK0]
  have hmain : quotientAt (I := I) (M := M) S A rho t x ^ 2 ≤
      Real.exp (2 * C * rho * (t - t₀)) * K ^ 2 := by
    have hexp : 0 ≤ Real.exp (2 * C * rho * (t - t₀)) := (Real.exp_pos _).le
    nlinarith [hsq', hKsq, hexp]
  calc
    quotientAt (I := I) (M := M) S A rho t x =
        Real.sqrt (quotientAt (I := I) (M := M) S A rho t x ^ 2) :=
      (Real.sqrt_sq hq).symm
    _ ≤ Real.sqrt (Real.exp (2 * C * rho * (t - t₀)) * K ^ 2) :=
      Real.sqrt_le_sqrt hmain
    _ = Real.sqrt (Real.exp (2 * C * rho * (t - t₀))) * Real.sqrt (K ^ 2) := by
      rw [Real.sqrt_mul (Real.exp_pos _).le]
    _ = Real.exp (C * rho * (t - t₀)) * K := by
      rw [Real.sqrt_sq hK0]
      congr 1
      rw [← Real.exp_half]
      congr 1
      ring

/-- The supremum of the Anderson--Chow quotient over the manifold. -/
noncomputable def quotientSup (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2) (rho t : ℝ) : ℝ :=
  sSup (Set.range (fun x : M => quotientAt (I := I) (M := M) S A rho t x))

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The weighted maximum principle for the Anderson--Chow quotient: if
`exp (-C rho (t - t₀)) q` is a heat subsolution, then `q` grows at most like
`exp (C rho (t - t₀))`.  This is the scalar maximum principle of
`LieDerivative.lean` applied after multiplying by the exponential weight. -/
theorem quotient_sup_le_exp_of_weighted_subsolution
    [CompactSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {t₀ T : ℝ} (hT : t₀ ≤ T) (q : ℝ → M → ℝ) (C rho K : ℝ)
    (hw : DifferentialGeometry.Analysis.Parabolic.IsHeatSubsolutionOn
      (RealTimeInterval.closed t₀ T hT) G
      (fun t x => Real.exp (-C * rho * (t - t₀)) * q t x))
    (hinit : ∀ x : M, q t₀ x ≤ K) :
    ∀ t ∈ Set.Icc t₀ T, ∀ x : M,
      q t x ≤ Real.exp (C * rho * (t - t₀)) * K := by
  have hinit' : ∀ x : M, Real.exp (-C * rho * (t₀ - t₀)) * q t₀ x ≤ K := by
    intro x
    simpa using hinit x
  have hle := le_const_of_isHeatSubsolutionOn_from (I := I) G hT
    (fun t x => Real.exp (-C * rho * (t - t₀)) * q t x) K hw hinit'
  intro t ht x
  have h1 : Real.exp (-C * rho * (t - t₀)) * q t x ≤ K := hle t ht x
  have hexp : 0 < Real.exp (-C * rho * (t - t₀)) := Real.exp_pos _
  have h3 : q t x ≤ K / Real.exp (-C * rho * (t - t₀)) := by
    rw [le_div_iff₀ hexp]
    linarith
  have h4 : K / Real.exp (-C * rho * (t - t₀)) =
      K * Real.exp (C * rho * (t - t₀)) := by
    rw [show -C * rho * (t - t₀) = -(C * rho * (t - t₀)) by ring, Real.exp_neg]
    field_simp
  linarith

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Conditional form of the manifold-level Anderson--Chow pinching bound: if
the weighted quotient of a Ricci flow `S` and a symmetric two-tensor family
`A` is already known to be a heat subsolution, then the quotient obeys the
exponential-in-time bound of the manuscript's Lemma `lem:ac-uniform-start`.
This is the maximum-principle half of the required theorem; the derivation of
`hsub` from the Lichnerowicz equation is the missing analytic bridge (see
`the project notes`). -/
theorem andersonChow_pinching_of_weighted_subsolution [CompactSpace M] [Nonempty M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (S : SolutionOn (I := I) (M := M) D)
    (A : ℝ → Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) 2)
    {t₀ T : ℝ} (hT : t₀ ≤ T) (rho C : ℝ)
    (hpos : ∀ t ∈ Set.Icc t₀ T, ∀ x : M,
      0 < ricciScalarAt (I := I) (M := M) S t x + rho)
    (hsub : DifferentialGeometry.Analysis.Parabolic.IsHeatSubsolutionOn
      (RealTimeInterval.closed t₀ T hT) (ricciFlowConnectionFamily (I := I) (M := M) S)
      (fun t x => Real.exp (-C * rho * (t - t₀)) *
        quotientAt (I := I) (M := M) S A rho t x)) :
    ∀ t ∈ Set.Icc t₀ T,
      quotientSup (I := I) (M := M) S A rho t ≤
        Real.exp (C * rho * (t - t₀)) *
          quotientSup (I := I) (M := M) S A rho t₀ := by
  have hqnonneg : ∀ t ∈ Set.Icc t₀ T, ∀ x : M,
      0 ≤ quotientAt (I := I) (M := M) S A rho t x := by
    intro t ht x
    exact div_nonneg (Real.sqrt_nonneg _) (le_of_lt (hpos t ht x))
  have hcont : ∀ t ∈ Set.Icc t₀ T,
      Continuous (fun x : M => quotientAt (I := I) (M := M) S A rho t x) := by
    intro t ht
    have hsm := hsub.sliceSmooth t ht
    have hc : Continuous (fun x : M =>
        Real.exp (-C * rho * (t - t₀)) *
          quotientAt (I := I) (M := M) S A rho t x) := hsm.continuous
    have hrewrite : (fun x : M => quotientAt (I := I) (M := M) S A rho t x) =
        fun x : M => (Real.exp (-C * rho * (t - t₀)) *
          quotientAt (I := I) (M := M) S A rho t x) /
            Real.exp (-C * rho * (t - t₀)) := by
      funext x
      field_simp [ne_of_gt (Real.exp_pos (-C * rho * (t - t₀)))]
    rw [hrewrite]
    exact hc.div_const _
  have ht₀ : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, hT⟩
  have hKbdd : BddAbove (Set.range (fun x : M =>
      quotientAt (I := I) (M := M) S A rho t₀ x)) :=
    (isCompact_range (hcont t₀ ht₀)).bddAbove
  have hpoint := quotient_sup_le_exp_of_weighted_subsolution (I := I) (M := M)
    (ricciFlowConnectionFamily (I := I) (M := M) S) hT
    (fun t x => quotientAt (I := I) (M := M) S A rho t x) C rho
    (quotientSup (I := I) (M := M) S A rho t₀) hsub
    (fun x => le_csSup hKbdd (Set.mem_range_self x))
  intro t ht
  have hbdd : BddAbove (Set.range (fun x : M =>
      quotientAt (I := I) (M := M) S A rho t x)) :=
    (isCompact_range (hcont t ht)).bddAbove
  have hb : ∀ y : ℝ, y ∈ Set.range (fun x : M =>
      quotientAt (I := I) (M := M) S A rho t x) →
      y ≤ Real.exp (C * rho * (t - t₀)) *
        quotientSup (I := I) (M := M) S A rho t₀ := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact hpoint t ht x
  exact csSup_le (Set.range_nonempty _) hb

end ManifoldPinching

/-- The pointwise quotient inequality obtained by combining the completed-square
identity `quotient_evolution_identity` with the reaction bound: under the
evolution identities, nonnegativity of the squared gradient term, the
Anderson--Chow inequality, and `Q <= C0 d u`, the quotient satisfies
`(∂t - Δ) q <= (2/d) <∇d,∇q> + 4 C0 rho q`. -/
theorem quotient_evolution_inequality
    (u d ut dt lapu lapd lapq graddq gradud graddd gradh2 Q ric2 R rho C0 : ℝ)
    (hd : 0 < d) (hrho : 0 ≤ rho) (hdR : d = R + rho)
    (hu : ut - lapu = -2 * gradh2 + 4 * Q)
    (hd_ev : dt - lapd = 2 * ric2)
    (hlapq : lapq = lapu / d ^ 2 - 2 * u * lapd / d ^ 3 +
      6 * u * graddd / d ^ 4 - 4 * gradud / d ^ 3)
    (hgrad : graddq = gradud / d ^ 2 - 2 * u * graddd / d ^ 3)
    (hgradsq : 0 ≤ d ^ 2 * gradh2 - d * gradud + u * graddd)
    (hAC : 0 ≤ u * ric2 - R * Q) (hQ : Q ≤ C0 * d * u) :
    ut / d ^ 2 - 2 * u * dt / d ^ 3 - lapq ≤
      2 / d * graddq + 4 * C0 * rho * (u / d ^ 2) := by
  rw [quotient_evolution_identity u d ut dt lapu lapd lapq graddq gradud
    graddd gradh2 Q ric2 (ne_of_gt hd) hu hd_ev hlapq hgrad]
  have hbound := quotient_reaction_bound u d Q ric2 R rho C0 hd hrho hdR hAC hQ
  have hsquare : 0 ≤ 2 / d ^ 4 * (d ^ 2 * gradh2 - d * gradud + u * graddd) := by
    have hd4 : 0 ≤ d ^ 4 := by positivity
    positivity
  nlinarith [hbound, hsquare]

end Linearized

end RicciFlow

end DifferentialGeometry
