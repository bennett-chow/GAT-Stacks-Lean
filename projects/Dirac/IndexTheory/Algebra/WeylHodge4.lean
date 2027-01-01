import IndexTheory.Algebra.HodgeCurvatureBlocks4

/-! # Weyl matrix invariance under Hodge star -/
noncomputable section
open scoped BigOperators Matrix
namespace IndexTheory.CurvatureCoordinates4

/-- The algebraic Weyl operator commutes with the complementary-pair Hodge star. -/
theorem weylMatrix_hodgeStarMatrix (c : Coefficients) :
    weylMatrix c * hodgeStarMatrix = hodgeStarMatrix * weylMatrix c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, weylMatrix, hodgeStarMatrix,
      matrix, twoFormActionMatrix, ricciMatrix_eq, scalar, Matrix.one_apply] <;> ring

end IndexTheory.CurvatureCoordinates4
