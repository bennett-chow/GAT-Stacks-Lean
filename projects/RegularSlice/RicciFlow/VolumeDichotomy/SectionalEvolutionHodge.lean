import RicciFlow.VolumeDichotomy.RankOneLimit
import DifferentialGeometry.Analysis.Convex.MatrixRayleigh
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.LeastEigenvalue
import DifferentialGeometry.Geometry.Curvature.OperatorNaturality
import DifferentialGeometry.Geometry.Curvature.OperatorScaling

/-! Cyclic horizontal Hodge coefficients and the intrinsic sectional minimum.
The only coordinate discrepancy is the fixed orthogonal signed permutation
between `(12,20,01)` and the pinned bivector ordering `(01,02,12)`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

def horizontalHodgeOrderChange : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem horizontalHodgeOrderChange_orthogonal :
    horizontalHodgeOrderChange * horizontalHodgeOrderChange.transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [horizontalHodgeOrderChange, Matrix.mul_apply, Fin.sum_univ_three]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Exact signed-permutation identification of the actual tensor coefficients. -/
theorem pointwiseHorizontalHodgeMatrix_eq_signed_conjugate
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) :
    pointwiseHorizontalHodgeMatrix g x B =
      horizontalHodgeOrderChange.transpose *
      curvatureOperatorMatrixAt x B (metricAlgebraicCurvatureTensorAt g x) *
        horizontalHodgeOrderChange := by
  have hsym := mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp
    (metricAlgebraicCurvatureTensorAt g x).property
  have hstd (a b c d : Fin 3) :
      tensor04StandardAt (metricAlgebraicCurvatureTensorAt g x).val
        (B a) (B b) (B c) (B d) = metricRm04 g x ![B a, B b, B c, B d] := by
    rw [metricRm04_apply]
    rfl
  have hvec (a b c d : TangentSpace I x) : vec4 a b c d = ![a, b, c, d] := by
    ext k
    fin_cases k <;> rfl
  have hfirst (a b c d : Fin 3) :
      metricRm04At g x ![B a, B b, B c, B d] =
        -metricRm04At g x ![B b, B a, B c, B d] := by
    simpa only [hstd, metricRm04_apply] using hsym.1 (B a) (B b) (B c) (B d)
  have hlast (a b c d : Fin 3) :
      metricRm04At g x ![B a, B b, B c, B d] =
        -metricRm04At g x ![B a, B b, B d, B c] := by
    simpa only [hstd, metricRm04_apply] using hsym.2.1 (B a) (B b) (B c) (B d)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
      horizontalHodgeOrderChange, Matrix.cons_transpose, Matrix.mul_apply, Matrix.of_apply,
      curvatureOperatorMatrixAt, metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3,
      tensor04StandardAt_apply, hvec, Fin.sum_univ_three, ↓reduceIte, zero_mul,
      Matrix.cons_val_one, Matrix.transpose_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      one_ne_zero, add_zero, Matrix.cons_val, Fin.reduceEq, one_mul, zero_add, mul_zero, mul_one]
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, horizontalHodgeOrderChange, Matrix.cons_transpose,
      Matrix.mul_apply, Matrix.of_apply, curvatureOperatorMatrixAt,
      metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3, tensor04StandardAt_apply, hvec,
      Fin.sum_univ_three, ↓reduceIte, zero_mul, Matrix.transpose_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, one_ne_zero, add_zero, Matrix.cons_val, Fin.reduceEq, one_mul,
      zero_add, mul_zero, mul_neg, mul_one]
    exact hlast 1 2 0 2
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero,
      Fin.reduceFinMk, Matrix.cons_val, horizontalHodgeOrderChange, Matrix.cons_transpose,
      Matrix.mul_apply, Matrix.of_apply, curvatureOperatorMatrixAt,
      metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3, tensor04StandardAt_apply, hvec,
      Fin.sum_univ_three, ↓reduceIte, zero_mul, Matrix.cons_val_one, Matrix.transpose_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, one_ne_zero, add_zero, Fin.reduceEq, one_mul,
      zero_add, mul_one, mul_zero]
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.zero_eta, horizontalHodgeOrderChange, Matrix.cons_transpose,
      Matrix.mul_apply, Matrix.of_apply, curvatureOperatorMatrixAt,
      metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3, tensor04StandardAt_apply, hvec,
      Fin.sum_univ_three, ↓reduceIte, zero_mul, Matrix.transpose_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, one_ne_zero, neg_mul, one_mul, zero_add, Matrix.cons_val,
      Fin.reduceEq, add_zero, Finset.sum_neg_distrib, mul_zero, mul_one]
    exact hfirst 2 0 2 1
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, horizontalHodgeOrderChange, Matrix.cons_transpose, Matrix.mul_apply,
      Matrix.of_apply, curvatureOperatorMatrixAt, metricAlgebraicCurvatureTensorAt_coe,
      bivectorIndex3, tensor04StandardAt_apply, hvec, Fin.sum_univ_three, ↓reduceIte, zero_mul,
      Matrix.transpose_apply, Matrix.cons_val', Matrix.cons_val_fin_one, one_ne_zero, neg_mul,
      one_mul, zero_add, Matrix.cons_val, Fin.reduceEq, add_zero, Finset.sum_neg_distrib,
      mul_zero, mul_neg, mul_one, neg_neg]
    rw [hfirst 2 0 0 2, hlast 0 2 0 2, neg_neg]
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Fin.reduceFinMk, Matrix.cons_val, horizontalHodgeOrderChange,
      Matrix.cons_transpose, Matrix.mul_apply, Matrix.of_apply, curvatureOperatorMatrixAt,
      metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3, tensor04StandardAt_apply, hvec,
      Fin.sum_univ_three, ↓reduceIte, zero_mul, Matrix.transpose_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, one_ne_zero, neg_mul, one_mul, zero_add, Fin.reduceEq, add_zero,
      Finset.sum_neg_distrib, mul_one, mul_zero]
    exact hfirst 2 0 1 0
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      Fin.zero_eta, Matrix.cons_val_zero, horizontalHodgeOrderChange, Matrix.cons_transpose,
      Matrix.mul_apply, Matrix.of_apply, curvatureOperatorMatrixAt,
      metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3, tensor04StandardAt_apply, hvec,
      Fin.sum_univ_three, ↓reduceIte, one_mul, Matrix.cons_val_one, Matrix.transpose_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, one_ne_zero, zero_mul, add_zero, Fin.reduceEq,
      mul_zero, mul_one, zero_add]
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, horizontalHodgeOrderChange,
      Matrix.cons_transpose, Matrix.mul_apply, Matrix.of_apply, curvatureOperatorMatrixAt,
      metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3, tensor04StandardAt_apply, hvec,
      Fin.sum_univ_three, ↓reduceIte, one_mul, Matrix.transpose_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, one_ne_zero, zero_mul, add_zero, Fin.reduceEq, mul_zero, mul_neg,
      mul_one, zero_add]
    exact hlast 0 1 0 2
  · simp only [pointwiseHorizontalHodgeMatrix, metricRm04_apply, horizontalHodgePair,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      horizontalHodgeOrderChange, Matrix.cons_transpose, Matrix.mul_apply, Matrix.of_apply,
      curvatureOperatorMatrixAt, metricAlgebraicCurvatureTensorAt_coe, bivectorIndex3,
      tensor04StandardAt_apply, hvec, Fin.sum_univ_three, Matrix.cons_val_zero, ↓reduceIte,
      one_mul, Matrix.cons_val_one, Matrix.transpose_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, one_ne_zero, zero_mul, add_zero, Fin.reduceEq, mul_one, mul_zero]

/-- The least matrix Rayleigh value in the actual cyclic Hodge frame is the
intrinsic least sectional-curvature eigenvalue. -/
theorem minimumRayleigh_pointwiseHorizontalHodgeMatrix
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hB : OrthonormalBasisAt g x B) :
    minimumRayleighQuotient3 (pointwiseHorizontalHodgeMatrix g x B) =
      leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x) := by
  let C := curvatureOperatorMatrixAt x B (metricAlgebraicCurvatureTensorAt g x)
  have hC : C.IsHermitian := curvatureOperatorMatrixAt_isHermitian x B _
  have hH :
      (horizontalHodgeOrderChange.transpose * C * horizontalHodgeOrderChange).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_mul horizontalHodgeOrderChange hC
  rw [pointwiseHorizontalHodgeMatrix_eq_signed_conjugate,
    minimumRayleighQuotient3_eq_min_eigenvalue hH,
    eigenvalues₀_eq_of_charpoly_eq_real hH hC
      (charpoly_orthogonal_conj horizontalHodgeOrderChange_orthogonal),
    leastCurvatureOperatorEigenvalueAt_eq_sectionalMin g x B hB]
  rfl

end RicciFlow.VolumeDichotomy
