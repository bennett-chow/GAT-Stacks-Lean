import Continuation.SignatureCurvatureAlgebra.CurvatureTensor4
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Symmetric curvature matrices and twenty independent coordinates

The only relation beyond symmetry for a four-dimensional curvature-operator
matrix is A₀₅ − A₁₄ + A₂₃ = 0 in the ordered bivectors 01,02,03,12,13,23.
This file proves the converse reconstruction, not just the identities of a
matrix that was already constructed from twenty coordinates.
-/

namespace IndexTheory.CurvatureCoordinates4

/-- Read the twenty independent entries from a bivector matrix. -/
def ofMatrix (A : Matrix (Fin 6) (Fin 6) ℝ) : Coefficients where
  a00 := A 0 0
  a01 := A 0 1
  a02 := A 0 2
  a03 := A 0 3
  a04 := A 0 4
  a05 := A 0 5
  a11 := A 1 1
  a12 := A 1 2
  a13 := A 1 3
  a14 := A 1 4
  a15 := A 1 5
  a22 := A 2 2
  a24 := A 2 4
  a25 := A 2 5
  a33 := A 3 3
  a34 := A 3 4
  a35 := A 3 5
  a44 := A 4 4
  a45 := A 4 5
  a55 := A 5 5

@[simp] theorem ofMatrix_matrix (c : Coefficients) : ofMatrix (matrix c) = c := by
  cases c
  rfl

theorem matrix_injective : Function.Injective matrix :=
  Function.LeftInverse.injective ofMatrix_matrix

/-- Symmetry and the one Bianchi relation are sufficient to reconstruct the
entire matrix from its twenty independent coordinates. -/
theorem matrix_ofMatrix (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : A.IsSymm) (hB : A 0 5 - A 1 4 + A 2 3 = 0) : matrix (ofMatrix A) = A := by
  have h23 : A 1 4 - A 0 5 = A 2 3 := by linarith
  have hsym (i j : Fin 6) : A i j = A j i := by
    exact (congrFun (congrFun hs i) j).symm
  have h32 : A 1 4 - A 0 5 = A 3 2 := h23.trans (hsym 2 3)
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h23 | exact h32 | exact hsym _ _

/-- The exact twenty-coordinate parametrization of the symmetric curvature
matrices satisfying the dimension-four Bianchi relation. -/
def matrixEquiv : Coefficients ≃
    {A : Matrix (Fin 6) (Fin 6) ℝ // A.IsSymm ∧ A 0 5 - A 1 4 + A 2 3 = 0} where
  toFun c := ⟨matrix c, ⟨by
    ext i j
    exact matrix_symm c j i, by
    change c.a05 - c.a14 + (c.a14 - c.a05) = 0
    ring⟩⟩
  invFun A := ofMatrix A.val
  left_inv := ofMatrix_matrix
  right_inv A := Subtype.ext (matrix_ofMatrix A.val A.property.1 A.property.2)

/-- Every matrix with the stated symmetry and Bianchi relation is realized by
an array with both skew symmetries, pair symmetry, and the full Bianchi law. -/
theorem exists_curvature_array_of_matrix (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : A.IsSymm) (hB : A 0 5 - A 1 4 + A 2 3 = 0) :
    ∃ T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ i j k l, T i j k l = -T j i k l) ∧
      (∀ i j k l, T i j k l = -T i j l k) ∧
      (∀ i j k l, T i j k l = T k l i j) ∧
      (∀ i j k l, T i j k l + T j k i l + T k i j l = 0) ∧
      ∀ p q, T (pairLeft p) (pairRight p) (pairLeft q) (pairRight q) = A p q := by
  refine ⟨tensor (ofMatrix A), tensor_skew_first _, tensor_skew_last _,
    tensor_pair_swap _, tensor_bianchi _, ?_⟩
  intro p q
  rw [tensor_pair, matrix_ofMatrix A hs hB]

end IndexTheory.CurvatureCoordinates4
