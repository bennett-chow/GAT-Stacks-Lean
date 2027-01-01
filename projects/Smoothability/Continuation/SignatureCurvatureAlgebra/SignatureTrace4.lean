import Continuation.SignatureCurvatureAlgebra.CurvatureMatrix4
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Signature contractions of four-dimensional algebraic curvature

These are finite algebra identities. The negative Weitzenböck matrix is not
identified here with a differential operator; that geometric theorem remains
an independent prerequisite of the signature heat calculation.
-/
noncomputable section
open scoped BigOperators Matrix
namespace IndexTheory.CurvatureCoordinates4

/-- Matrix of Hodge star in the positive orthonormal coordinates 01,02,03,12,13,23. -/
def hodgeStarMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0,0,0,0,0,1; 0,0,0,0,-1,0; 0,0,0,1,0,0;
     0,0,1,0,0,0; 0,-1,0,0,0,0; 1,0,0,0,0,0]

/-- The negative slot action of a tangent endomorphism on covariant two-forms. -/
def twoFormActionMatrix (B : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-B 0 0-B 1 1, -B 2 1, -B 3 1, B 2 0, B 3 0, 0;
     -B 1 2, -B 0 0-B 2 2, -B 3 2, -B 1 0, 0, B 3 0;
     -B 1 3, -B 2 3, -B 0 0-B 3 3, 0, -B 1 0, -B 2 0;
     B 0 2, -B 0 1, 0, -B 1 1-B 2 2, -B 3 2, B 3 1;
     B 0 3, 0, -B 0 1, -B 2 3, -B 1 1-B 3 3, -B 2 1;
     0, B 0 3, -B 0 2, B 1 3, -B 1 2, -B 2 2-B 3 3]

/-- The induced curvature matrix includes the covariant representation map. -/
def curvatureTwoFormMatrix (c : Coefficients) (i j : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  twoFormActionMatrix (fun r s => tensor c i j r s)

/-- Algebraic negative Weitzenböck potential, with the heat convention
`Delta = roughLaplacian - E`. This definition alone does not prove that identity. -/
def negativeWeitzenbockMatrix (c : Coefficients) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => 2 * matrix c i j + twoFormActionMatrix (ricciMatrix c) i j

theorem hodgeStarMatrix_mulVec (a : Fin 6 → ℝ) :
    hodgeStarMatrix *ᵥ a = ![a 5,-a 4,a 3,a 2,-a 1,a 0] := by
  ext p
  fin_cases p <;> simp [hodgeStarMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The matrix is precisely the negative action in the two covariant slots. -/
theorem twoFormActionMatrix_mulVec (B : Matrix (Fin 4) (Fin 4) ℝ)
    (a : Fin 6 → ℝ) (p : Fin 6) :
    (twoFormActionMatrix B *ᵥ a) p =
      -(∑ r : Fin 4, B r (pairLeft p) * twoFormValue a r (pairRight p)) -
        ∑ r : Fin 4, B r (pairRight p) * twoFormValue a (pairLeft p) r := by
  fin_cases p <;>
    simp [twoFormActionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      pairLeft, pairRight, twoFormValue] <;> ring

private theorem trace_hodgeStarMatrix_mul (A : Matrix (Fin 6) (Fin 6) ℝ) :
    Matrix.trace (hodgeStarMatrix * A) =
      A 5 0 - A 4 1 + A 3 2 + A 2 3 - A 1 4 + A 0 5 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, hodgeStarMatrix, Fin.sum_univ_succ]
  ring

theorem trace_hodgeStarMatrix : Matrix.trace hodgeStarMatrix = 0 := by
  norm_num [Matrix.trace, Matrix.diag, hodgeStarMatrix, Fin.sum_univ_succ]

/-- Signature trace of the square of the covariant representation of a skew
endomorphism. Both independent slots contribute. -/
theorem trace_hodgeStarMatrix_twoFormActionMatrix_sq (a : Fin 6 → ℝ) :
    Matrix.trace (hodgeStarMatrix *
      (twoFormActionMatrix (twoFormValue a) * twoFormActionMatrix (twoFormValue a))) =
        -4 * wedgeTop a a := by
  rw [trace_hodgeStarMatrix_mul]
  simp [Matrix.mul_apply, twoFormActionMatrix, twoFormValue, wedgeTop, Fin.sum_univ_succ]
  ring

/-- The linear curvature contribution to the signature trace vanishes. -/
theorem trace_hodgeStarMatrix_negativeWeitzenbockMatrix (c : Coefficients) :
    Matrix.trace (hodgeStarMatrix * negativeWeitzenbockMatrix c) = 0 := by
  rw [trace_hodgeStarMatrix_mul]
  simp [negativeWeitzenbockMatrix, twoFormActionMatrix, ricciMatrix_eq, matrix]
  ring

/-- The Ricci and scalar terms cancel in the quadratic signature trace. -/
theorem trace_hodgeStarMatrix_negativeWeitzenbockMatrix_sq (c : Coefficients) :
    Matrix.trace (hodgeStarMatrix *
      (negativeWeitzenbockMatrix c * negativeWeitzenbockMatrix c)) =
        4 * Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) := by
  rw [trace_hodgeStarMatrix_mul, trace_hodgeStarMatrix_mul]
  simp only [Matrix.mul_apply]
  simp [negativeWeitzenbockMatrix, twoFormActionMatrix,
    ricciMatrix_eq, matrix, Fin.sum_univ_succ]
  ring

/-- Polarization of the full ordered-pair contraction; increasing pairs carry
one half of the ordered alternating-tensor pairing. -/
theorem sum_twoFormValue_mul (a b : Fin 6 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, twoFormValue a i j * twoFormValue b i j) =
      2 * ∑ p : Fin 6, a p * b p := by
  simp [Fin.sum_univ_succ, twoFormValue]
  ring

private theorem trace_hodgeStarMatrix_matrix_sq (c : Coefficients) :
    Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) =
      ∑ p : Fin 6, wedgeTop (matrix c p) (matrix c p) := by
  rw [trace_hodgeStarMatrix_mul]
  simp only [Matrix.mul_apply]
  simp [wedgeTop, matrix, Fin.sum_univ_succ]
  ring

private theorem curvatureTwoFormMatrix_eq (c : Coefficients) (i j : Fin 4) :
    curvatureTwoFormMatrix c i j =
      twoFormActionMatrix (twoFormValue (fun p => twoFormValue (matrix c p) i j)) := by
  unfold curvatureTwoFormMatrix
  congr 1
  funext r s
  exact tensor_pair_swap c i j r s

/-- The ordered-pair induced-curvature contraction has the signature
normalization -8; the Ricci block cancels. -/
theorem sum_trace_hodgeStarMatrix_curvatureTwoFormMatrix_sq (c : Coefficients) :
    (∑ i : Fin 4, ∑ j : Fin 4, Matrix.trace (hodgeStarMatrix *
      (curvatureTwoFormMatrix c i j * curvatureTwoFormMatrix c i j))) =
        -8 * Matrix.trace (hodgeStarMatrix * (matrix c * matrix c)) := by
  simp_rw [curvatureTwoFormMatrix_eq, trace_hodgeStarMatrix_twoFormActionMatrix_sq]
  rw [trace_hodgeStarMatrix_matrix_sq]
  simp_rw [← Finset.mul_sum]
  have h : (∑ i : Fin 4, ∑ j : Fin 4,
      wedgeTop (fun p => twoFormValue (matrix c p) i j)
        (fun p => twoFormValue (matrix c p) i j)) =
      2 * ∑ p : Fin 6, wedgeTop (matrix c p) (matrix c p) := by
    simp only [wedgeTop, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [sum_twoFormValue_mul]
    simp [Fin.sum_univ_succ, matrix]
    ring
  rw [h]
  ring

end IndexTheory.CurvatureCoordinates4

end
