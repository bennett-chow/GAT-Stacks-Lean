/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RankOneSpectrum
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric

/-! # Intrinsic three-dimensional curvature rank in arbitrary normed chart models -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy

/-- A nonzero positive diagonal matrix has rank one exactly when its squared
Hilbert–Schmidt norm equals its squared trace. -/
theorem nonnegative_diagonal_rank_one_iff_sum_sq
    (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) (hs : 0 < ∑ i, d i) :
    (Matrix.diagonal d).rank = 1 ↔ (∑ i, d i ^ 2) = (∑ i, d i)^2 := by
  classical
  have hcard : (Matrix.diagonal d).rank = ∑ i : Fin 3, (if d i ≠ 0 then 1 else 0 : ℕ) := by
    rw [Matrix.rank_diagonal,Fintype.card_subtype,Finset.sum_boole]
    rfl
  rw [hcard,Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hs
  have hprod (i j : Fin 3) : 0 ≤ d i * d j := mul_nonneg (hd i) (hd j)
  have hstrict (i j : Fin 3) : d i ≠ 0 → d j ≠ 0 → 0 < d i * d j :=
    fun hi hj => mul_pos (lt_of_le_of_ne (hd i) (Ne.symm hi)) (lt_of_le_of_ne (hd j) (Ne.symm hj))
  by_cases h₀ : d 0 = 0 <;> by_cases h₁ : d 1 = 0 <;> by_cases h₂ : d 2 = 0 <;>
    simp_all
  · nlinarith [hstrict 1 2 h₁ h₂]
  · nlinarith [hstrict 0 2 h₀ h₂]
  · nlinarith [hstrict 0 1 h₀ h₁]
  nlinarith [hstrict 0 1 h₀ h₁,hprod 0 2,hprod 1 2]


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension three, in the nonnegative cone and at positive scalar,
rank one is precisely the equality |Rm|² = S². Both sides are intrinsic
scalar invariants and therefore transport through unframed smooth convergence. -/
theorem curvature_rank_one_iff_normSq_eq_scalar_sq_normed
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ E = 3)
    (hcone : metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hpos : 0 < metricScalarAt g x) :
    Module.finrank ℝ (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x)) = 1 ↔
      normSq0S g x 4 (metricRm04At g x) = (metricScalarAt g x)^2 := by
  obtain ⟨b,a,c,e,hb,hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  let d : Fin 3 → ℝ := ![e/2,c/2,a/2]
  let T := metricAlgebraicCurvatureTensorAt g x
  have hmat : curvatureOperatorMatrixAt x b T = Matrix.diagonal d := by
    rw [metricCurvatureOperatorMatrixAt_eq_diagonal_of_ricciDiag g x b hb _ _ _ hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d,curvatureOperatorDiagonal3,sec12Ric3,sec13Ric3,sec23Ric3] <;> ring
  have hn (i : Fin 3) : 0 ≤ d i := by
    have hh := (traceNormalizedCurvatureOperatorMatrixAt_posSemidef_of_mem_nonnegativeCone
      x b T hcone).diag_nonneg (i := i)
    change 0 ≤ 2 * curvatureOperatorMatrixAt x b T i i at hh
    rw [hmat,Matrix.diagonal_apply_eq] at hh
    linarith
  have hsum : metricScalarAt g x = 2 * ∑ i, d i := by
    rw [hdiag.1,Fin.sum_univ_three]
    simp [d,ricciEigenScalar3]
    ring
  have hnorm : normSq0S g x 4 (metricRm04At g x) = 4 * ∑ i, d i ^ 2 := by
    have hh := inner0S_algebraic_eq_four_mul_operatorInner g x b hb T T
    change normSq0S g x 4 (metricRm04At g x) = _ at hh
    rw [hmat] at hh
    simpa [Matrix.diagonal_apply,pow_two] using hh
  have hrank : Module.finrank ℝ (curvatureOperatorImageAt g x T) =
      (curvatureOperatorMatrixAt x b T).rank :=
    (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank g x hdim).symm.trans
      (metricCurvatureOperatorRankAt_eq_matrix_rank_of_orthonormal g x hdim b hb)
  change Module.finrank ℝ (curvatureOperatorImageAt g x T) = 1 ↔ _
  rw [hrank,hmat,
    nonnegative_diagonal_rank_one_iff_sum_sq d hn (by linarith),hnorm,hsum]
  constructor <;> intro he <;> nlinarith

end RicciFlow.VolumeDichotomy

