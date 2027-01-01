import IndexTheory.Index.TwoFormRepresentation4
import IndexTheory.Algebra.CurvatureCoordinates4
import Mathlib.Tactic.Linarith

/-!
# The two finite signature curvature contractions

The input is the existing twenty-coordinate symmetric Bianchi curvature model.
Curvature acts through the exterior-square representation proved in the imported
file. The two Weyl matrices are the trace-free diagonal blocks in the positive
and negative star eigenspaces, with the same orthonormal normalization.

These finite polynomial theorems do not construct a Levi-Civita connection,
identify its Hodge Laplacian, or assert a heat expansion. Those geometric and
analytic adapters remain separate obligations.
-/

namespace IndexTheory.Index.SignatureCurvature4

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open scoped BigOperators Matrix
open TwoFormRepresentation4
open IndexTheory.CurvatureCoordinates4 (Coefficients matrix scalar)

/-- Orthogonal star eigenvectors, each of squared length two, in columns. -/
def chiralBasis : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 0, -1],
    ![0, -1, 0, 0, 1, 0], ![1, 0, 0, -1, 0, 0]]

/-- Star's diagonal form, with the self-dual block first. -/
def chiralStar : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![1, 1, 1, -1, -1, -1]

/-- Change of basis with inverse `chiralBasisᵀ / 2`. The common length cancels. -/
def toChiral (A : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 2 : ℝ) • (chiralBasisᵀ * A * chiralBasis)

/-- The self-dual trace-free curvature block. -/
def weylPlus (c : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => toChiral (matrix c) (i.castAdd 3) (j.castAdd 3) -
    if i = j then scalar c / 12 else 0

/-- The anti-self-dual trace-free curvature block. -/
def weylMinus (c : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => toChiral (matrix c) (i.natAdd 3) (j.natAdd 3) -
    if i = j then scalar c / 12 else 0

/-- Hilbert--Schmidt squared norm in the orthonormal chiral basis. -/
def normSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

/-- The difference of the two finite Weyl-operator squared norms. -/
def deltaW (c : Coefficients) : ℝ := normSq (weylPlus c) - normSq (weylMinus c)

/-- Ricci contraction in the increasing-bivector curvature convention. -/
def ricci (c : Coefficients) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![c.a00 + c.a11 + c.a22, c.a13 + c.a24, -c.a03 + c.a25, -c.a04 - c.a15],
    ![c.a13 + c.a24, c.a00 + c.a33 + c.a44, c.a01 + c.a45, c.a02 - c.a35],
    ![-c.a03 + c.a25, c.a01 + c.a45, c.a11 + c.a33 + c.a55, c.a12 + c.a34],
    ![-c.a04 - c.a15, c.a02 - c.a35, c.a12 + c.a34, c.a22 + c.a44 + c.a55]]

/-- Algebraic `E = 2 R - Ricci` in the exterior-square representation.
The differential Weitzenbock formula for the actual Hodge Laplacian is not
assumed or asserted by this definition. -/
def weitzenbockE (c : Coefficients) : Matrix (Fin 6) (Fin 6) ℝ :=
  (2 : ℝ) • matrix c - action (ricci c)

/-- Two-form curvature for an increasing pair of tangent directions. -/
def curvatureAction (c : Coefficients) (p : Fin 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  action (skewMatrix (fun a => matrix c a p))

/-- Both orders of the tangent directions occur in the heat coefficient. -/
def orderedCurvatureTrace (c : Coefficients) : ℝ :=
  2 * ∑ p, Matrix.trace (TwoFormRepresentation4.star * curvatureAction c p * curvatureAction c p)

/-- Extract the twenty independent entries of a symmetric Bianchi matrix. -/
def coordinatesOf (R : Matrix (Fin 6) (Fin 6) ℝ) : Coefficients where
  a00 := R 0 0
  a01 := R 0 1
  a02 := R 0 2
  a03 := R 0 3
  a04 := R 0 4
  a05 := R 0 5
  a11 := R 1 1
  a12 := R 1 2
  a13 := R 1 3
  a14 := R 1 4
  a15 := R 1 5
  a22 := R 2 2
  a24 := R 2 4
  a25 := R 2 5
  a33 := R 3 3
  a34 := R 3 4
  a35 := R 3 5
  a44 := R 4 4
  a45 := R 4 5
  a55 := R 5 5

/-- This model covers every symmetric curvature matrix satisfying Bianchi. -/
theorem matrix_coordinatesOf (R : Matrix (Fin 6) (Fin 6) ℝ)
    (hsymm : ∀ i j, R i j = R j i)
    (hbianchi : R 0 5 - R 1 4 + R 2 3 = 0) : matrix (coordinatesOf R) = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix, coordinatesOf]
  all_goals first | exact hsymm _ _ | linarith [hsymm 2 3]

/-- The associated tensor is skew in each index pair. -/
def curvatureTensor (c : Coefficients) (i j k l : Fin 4) : ℝ :=
  skewMatrix (fun a => skewMatrix (matrix c a) k l) i j

/-- Increasing-pair entries of an actual four-index tensor. -/
def matrixOfTensor (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  fun p q => R (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q)

/-- Independent-coordinate adapter for any four-index curvature tensor. -/
def tensorCoordinates (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Coefficients :=
  coordinatesOf (matrixOfTensor R)

/-- No algebraic curvature tensors are lost by the twenty-coordinate model.
The hypotheses are the ordinary two skew symmetries, pair symmetry and Bianchi. -/
theorem curvatureTensor_tensorCoordinates
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hleft : ∀ i j k l, R j i k l = -R i j k l)
    (hright : ∀ i j k l, R i j l k = -R i j k l)
    (hpair : ∀ i j k l, R i j k l = R k l i j)
    (hbianchi : ∀ i j k l, R i j k l + R i k l j + R i l j k = 0) :
    curvatureTensor (tensorCoordinates R) = R := by
  have hm : matrix (tensorCoordinates R) = matrixOfTensor R := by
    apply matrix_coordinatesOf
    · intro i j
      exact hpair _ _ _ _
    · change R 0 1 2 3 - R 0 2 1 3 + R 0 3 1 2 = 0
      linarith [hbianchi 0 1 2 3, hright 0 2 1 3]
  have hin (p : Fin 6) : skewMatrix (matrixOfTensor R p) =
      (fun k l => R (pairFirst p) (pairSecond p) k l) :=
    skewMatrix_entries _ (hright _ _)
  funext i j k l
  simp only [curvatureTensor, hm, hin]
  exact congrFun (congrFun (skewMatrix_entries (fun a b => R a b k l)
    (fun a b => hleft a b k l)) i) j

/-- Curvature endomorphism for all ordered pairs of tangent directions. -/
def tangentCurvature (c : Coefficients) (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a b => curvatureTensor c a b i j

/-- The coordinate Ricci matrix is the actual tensor contraction of this model. -/
theorem ricci_eq_contraction (c : Coefficients) (i j : Fin 4) :
    ricci c i j = ∑ k, curvatureTensor c k i k j := by
  fin_cases i <;> fin_cases j <;>
    simp [ricci, curvatureTensor, skewMatrix, matrix, Fin.sum_univ_succ] <;> ring

/-- Scalar curvature is the double tensor contraction. -/
theorem scalar_eq_trace_ricci (c : Coefficients) : scalar c = Matrix.trace (ricci c) := by
  simp [scalar, Matrix.trace, Matrix.diag, ricci, Fin.sum_univ_succ]
  ring

/-- The unnormalized eigenbasis has exactly the claimed metric normalization. -/
theorem chiralBasis_transpose_mul : chiralBasisᵀ * chiralBasis = (2 : ℝ) • 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [chiralBasis, Matrix.transpose_apply, Fin.sum_univ_succ]

theorem star_chiralBasis : TwoFormRepresentation4.star * chiralBasis = chiralBasis * chiralStar := by
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [TwoFormRepresentation4.star, chiralBasis, chiralStar, Matrix.diagonal, Fin.sum_univ_succ]

/-- Bianchi forces the trace of each Weyl block to vanish. -/
theorem trace_weylPlus (c : Coefficients) : Matrix.trace (weylPlus c) = 0 := by
  simp only [Matrix.trace, Matrix.diag, weylPlus, toChiral, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  simp [chiralBasis, matrix, scalar, Fin.sum_univ_succ]
  ring

theorem trace_weylMinus (c : Coefficients) : Matrix.trace (weylMinus c) = 0 := by
  simp only [Matrix.trace, Matrix.diag, weylMinus, toChiral, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  simp [chiralBasis, matrix, scalar, Fin.sum_univ_succ]
  ring

/-- The self-dual Hodge potential block has the required scalar normalization. -/
theorem toChiral_weitzenbockE_plus (c : Coefficients) (i j : Fin 3) :
    toChiral (weitzenbockE c) (i.castAdd 3) (j.castAdd 3) =
      2 * weylPlus c i j - if i = j then scalar c / 3 else 0 := by
  simp only [toChiral, weylPlus, weitzenbockE, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [chiralBasis, action, ricci, matrix, scalar, Fin.sum_univ_succ] <;> ring

/-- The anti-self-dual Hodge potential block has the same scalar normalization. -/
theorem toChiral_weitzenbockE_minus (c : Coefficients) (i j : Fin 3) :
    toChiral (weitzenbockE c) (i.natAdd 3) (j.natAdd 3) =
      2 * weylMinus c i j - if i = j then scalar c / 3 else 0 := by
  simp only [toChiral, weylMinus, weitzenbockE, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [chiralBasis, action, ricci, matrix, scalar, Fin.sum_univ_succ] <;> ring

/-- The algebraic Hodge potential preserves the two star eigenspaces. -/
theorem weitzenbockE_commutes_star (c : Coefficients) :
    weitzenbockE c * TwoFormRepresentation4.star =
      TwoFormRepresentation4.star * weitzenbockE c := by
  ext i j
  simp only [Matrix.mul_apply, weitzenbockE, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [TwoFormRepresentation4.star, action, ricci, matrix, Fin.sum_univ_succ] <;> ring

/-- The Pontryagin contraction is the difference of the two Weyl norms.
Off-diagonal Ricci blocks cancel, and Bianchi cancels the scalar terms. -/
theorem deltaW_eq_wedge_sum (c : Coefficients) :
    deltaW c = ∑ p, wedgeTop (fun a => matrix c a p) (fun a => matrix c a p) := by
  simp only [deltaW, normSq, weylPlus, weylMinus, toChiral, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  simp [chiralBasis, matrix, scalar, wedgeTop, Fin.sum_univ_succ]
  ring

/-- The zero-order inserted trace vanishes for the algebraic Hodge potential. -/
theorem trace_star_weitzenbockE (c : Coefficients) :
    Matrix.trace (TwoFormRepresentation4.star * weitzenbockE c) = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, weitzenbockE,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp [TwoFormRepresentation4.star, action, ricci, matrix, Fin.sum_univ_succ]
  ring

/-- First finite target for the surviving signature heat coefficient. -/
theorem trace_star_weitzenbockE_squared (c : Coefficients) :
    Matrix.trace (TwoFormRepresentation4.star * weitzenbockE c * weitzenbockE c) = 4 * deltaW c := by
  rw [deltaW_eq_wedge_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, weitzenbockE,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp [TwoFormRepresentation4.star, action, ricci, matrix, wedgeTop, Fin.sum_univ_succ]
  ring

/-- Second finite target, including the factor two from ordered tangent pairs. -/
theorem orderedCurvatureTrace_eq (c : Coefficients) :
    orderedCurvatureTrace c = -8 * deltaW c := by
  simp only [orderedCurvatureTrace, curvatureAction, trace_star_action_mul]
  rw [deltaW_eq_wedge_sum]
  rw [← Finset.mul_sum]
  ring

/-- The increasing-pair convention agrees with an actual sum over all sixteen
ordered pairs, including the vanishing diagonal entries. -/
theorem orderedCurvatureTrace_eq_full_sum (c : Coefficients) :
    orderedCurvatureTrace c = ∑ i : Fin 4, ∑ j : Fin 4,
      Matrix.trace (TwoFormRepresentation4.star * action (tangentCurvature c i j) *
        action (tangentCurvature c i j)) := by
  change orderedCurvatureTrace c = ∑ i : Fin 4, ∑ j : Fin 4,
    Matrix.trace (TwoFormRepresentation4.star *
      action (skewMatrix (fun a => skewMatrix (matrix c a) i j)) *
      action (skewMatrix (fun a => skewMatrix (matrix c a) i j)))
  simp only [orderedCurvatureTrace, curvatureAction, trace_star_action_mul]
  simp [wedgeTop, skewMatrix, matrix, Fin.sum_univ_succ]
  ring

/-- The required ordered-index two-form curvature identity. -/
theorem trace_star_curvature_squared (c : Coefficients) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      Matrix.trace (TwoFormRepresentation4.star * action (tangentCurvature c i j) *
        action (tangentCurvature c i j))) = -8 * deltaW c := by
  rw [← orderedCurvatureTrace_eq_full_sum, orderedCurvatureTrace_eq]

/-- The two contractions give the surviving inserted `U₂` polynomial.
This is a polynomial identity, not a theorem about an actual heat kernel. -/
theorem surviving_coefficient (c : Coefficients) :
    (1 / 2 : ℝ) * Matrix.trace (TwoFormRepresentation4.star * weitzenbockE c * weitzenbockE c) +
      (1 / 12 : ℝ) * orderedCurvatureTrace c = (4 / 3 : ℝ) * deltaW c := by
  rw [trace_star_weitzenbockE_squared, orderedCurvatureTrace_eq]
  ring

end
end IndexTheory.Index.SignatureCurvature4
