import Continuation.SignatureCurvatureAlgebra.All

/-! External uses of exact curvature reconstruction and nonzero signature contractions. -/
noncomputable section
open scoped Matrix BigOperators Matrix.Norms.Frobenius
open IndexTheory.CurvatureCoordinates4

example (A : Matrix (Fin 6) (Fin 6) ℝ) (hs : A.IsSymm)
    (hB : A 0 5 - A 1 4 + A 2 3 = 0) :
    matrix (matrixEquiv.symm ⟨A, hs, hB⟩) = A :=
  matrix_ofMatrix A hs hB

example (A : Matrix (Fin 6) (Fin 6) ℝ) (hs : A.IsSymm)
    (hB : A 0 5 - A 1 4 + A 2 3 = 0) :
    ∃ T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ i j k l, T i j k l = -T j i k l) ∧
      (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l = T k l i j) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0) ∧
      ∀ p q, T (pairLeft p) (pairRight p) (pairLeft q) (pairRight q) = A p q :=
  exists_curvature_array_of_matrix A hs hB

example (c : Coefficients) :
    matrixEquiv.symm (matrixEquiv c) = c := matrixEquiv.symm_apply_apply c

example (c : Coefficients) :
    Matrix.trace (hodgeStarMatrix *
      (negativeWeitzenbockMatrix c * negativeWeitzenbockMatrix c)) =
        4 * (‖selfDualWeylBlock c‖ ^ 2 - ‖antiSelfDualWeylBlock c‖ ^ 2) := by
  rw [trace_hodgeStarMatrix_negativeWeitzenbockMatrix_sq,
    trace_hodgeStar_matrix_sq_eq_weyl_norm]

example (c : Coefficients) :
    (∑ i : Fin 4, ∑ j : Fin 4, Matrix.trace (hodgeStarMatrix *
      (curvatureTwoFormMatrix c i j * curvatureTwoFormMatrix c i j))) =
        -8 * (‖selfDualWeylBlock c‖ ^ 2 - ‖antiSelfDualWeylBlock c‖ ^ 2) := by
  rw [sum_trace_hodgeStarMatrix_curvatureTwoFormMatrix_sq,
    trace_hodgeStar_matrix_sq_eq_weyl_norm]

private def curved (a : ℝ) : Coefficients where
  a00 := 1
  a01 := 0
  a02 := 0
  a03 := 0
  a04 := 0
  a05 := a
  a11 := -1
  a12 := 0
  a13 := 0
  a14 := a
  a15 := 0
  a22 := 0
  a24 := 0
  a25 := 0
  a33 := 0
  a34 := 0
  a35 := 0
  a44 := -1
  a45 := 0
  a55 := 1

private theorem curved_trace (a : ℝ) :
    Matrix.trace (hodgeStarMatrix * (matrix (curved a) * matrix (curved a))) = 8 * a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp [hodgeStarMatrix, matrix, curved, Fin.sum_univ_succ]
  ring

example : ‖selfDualWeylBlock (curved 1)‖ ^ 2 - ‖antiSelfDualWeylBlock (curved 1)‖ ^ 2 = 8 := by
  rw [← trace_hodgeStar_matrix_sq_eq_weyl_norm, curved_trace, mul_one]

example : ‖selfDualWeylBlock (curved (-1))‖ ^ 2 -
    ‖antiSelfDualWeylBlock (curved (-1))‖ ^ 2 = -8 := by
  rw [← trace_hodgeStar_matrix_sq_eq_weyl_norm, curved_trace]
  norm_num

example : Matrix.trace (hodgeStarMatrix *
    (negativeWeitzenbockMatrix (curved 1) * negativeWeitzenbockMatrix (curved 1))) = 32 := by
  rw [trace_hodgeStarMatrix_negativeWeitzenbockMatrix_sq, curved_trace]
  norm_num

example : (∑ i : Fin 4, ∑ j : Fin 4, Matrix.trace (hodgeStarMatrix *
    (curvatureTwoFormMatrix (curved 1) i j * curvatureTwoFormMatrix (curved 1) i j))) = -64 := by
  rw [sum_trace_hodgeStarMatrix_curvatureTwoFormMatrix_sq, curved_trace]
  norm_num
