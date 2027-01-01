import Continuation.SignatureCurvatureAlgebra.Normalization
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Explicit twenty-coordinate algebraic curvature model in dimension four

The ordered bivectors are 01,02,03,12,13,23. Self-adjointness is built into
`matrix`; the sole algebraic Bianchi relation A₀₅ − A₁₄ + A₂₃ = 0 is built
into A₂₃. This file checks the resulting finite polynomial identity.

OPEN: identify these coordinates with the canonical Levi-Civita curvature,
prove the contraction formulas from tensor definitions, and identify `wedgeTop`
with the existing exterior product. Those bridges are ALG01–ALG04 in the DAG.
-/

namespace IndexTheory.CurvatureCoordinates4

structure Coefficients where
  a00 : ℝ
  a01 : ℝ
  a02 : ℝ
  a03 : ℝ
  a04 : ℝ
  a05 : ℝ
  a11 : ℝ
  a12 : ℝ
  a13 : ℝ
  a14 : ℝ
  a15 : ℝ
  a22 : ℝ
  a24 : ℝ
  a25 : ℝ
  a33 : ℝ
  a34 : ℝ
  a35 : ℝ
  a44 : ℝ
  a45 : ℝ
  a55 : ℝ

/-- Symmetric curvature-operator matrix in the orthonormal bivector basis. -/
def matrix (c : Coefficients) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![c.a00, c.a01, c.a02, c.a03, c.a04, c.a05],
    ![c.a01, c.a11, c.a12, c.a13, c.a14, c.a15],
    ![c.a02, c.a12, c.a22, (c.a14 - c.a05), c.a24, c.a25],
    ![c.a03, c.a13, (c.a14 - c.a05), c.a33, c.a34, c.a35],
    ![c.a04, c.a14, c.a24, c.a34, c.a44, c.a45],
    ![c.a05, c.a15, c.a25, c.a35, c.a45, c.a55]]

/-- Coefficient of the oriented top form in the wedge of two coordinate 2-forms. -/
def wedgeTop (a b : Fin 6 → ℝ) : ℝ :=
  a 0 * b 5 - a 1 * b 4 + a 2 * b 3 +
    a 3 * b 2 - a 4 * b 1 + a 5 * b 0

/-- Coefficient of Pf(Ω) = Ω₀₁∧Ω₂₃ − Ω₀₂∧Ω₁₃ + Ω₀₃∧Ω₁₂. -/
def pfaffianCoefficient (c : Coefficients) : ℝ :=
  wedgeTop (matrix c 0) (matrix c 5) -
    wedgeTop (matrix c 1) (matrix c 4) +
    wedgeTop (matrix c 2) (matrix c 3)

/-- Coordinate expression for the FULL four-tensor squared norm, not operator norm. -/
def fullTensorNormSq (c : Coefficients) : ℝ :=
  4 * (c.a00 ^ 2 + c.a11 ^ 2 + c.a22 ^ 2 + c.a33 ^ 2 + c.a44 ^ 2 + c.a55 ^ 2 +
    2 * (c.a01 ^ 2 + c.a02 ^ 2 + c.a03 ^ 2 + c.a04 ^ 2 + c.a05 ^ 2 + c.a12 ^ 2 +
      c.a13 ^ 2 + c.a14 ^ 2 + c.a15 ^ 2 + (c.a14 - c.a05) ^ 2 + c.a24 ^ 2 + c.a25 ^ 2 +
      c.a34 ^ 2 + c.a35 ^ 2 + c.a45 ^ 2))

/-- Coordinate expression for the squared norm of the Ricci contraction. -/
def ricciNormSq (c : Coefficients) : ℝ :=
  (c.a00 + c.a11 + c.a22) ^ 2 +
    (c.a00 + c.a33 + c.a44) ^ 2 +
    (c.a11 + c.a33 + c.a55) ^ 2 +
    (c.a22 + c.a44 + c.a55) ^ 2 +
    2 * ((c.a13 + c.a24) ^ 2 + (-c.a03 + c.a25) ^ 2 + (-c.a04 - c.a15) ^ 2 +
      (c.a01 + c.a45) ^ 2 + (c.a02 - c.a35) ^ 2 + (c.a12 + c.a34) ^ 2)

/-- Coordinate expression for scalar curvature. -/
def scalar (c : Coefficients) : ℝ :=
  2 * (c.a00 + c.a11 + c.a22 + c.a33 + c.a44 + c.a55)

/-- The finite polynomial at the heart of the dimension-four Pfaffian identity.
This does not assert the still-open differential-geometric identification. -/
theorem pfaffianCoefficient_eq_eulerPolynomial (c : Coefficients) :
    8 * pfaffianCoefficient c =
      IndexTheory.eulerPolynomial4 (fullTensorNormSq c) (ricciNormSq c) (scalar c) := by
  simp only [pfaffianCoefficient, wedgeTop, matrix, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  unfold fullTensorNormSq ricciNormSq scalar IndexTheory.eulerPolynomial4
  ring

end IndexTheory.CurvatureCoordinates4
