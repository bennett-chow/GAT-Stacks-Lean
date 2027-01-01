import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankReduction

/-! # Intrinsic scalar reaction and the three-dimensional sectional operator -/
noncomputable section
open Bundle Manifold Matrix
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- In a Ricci eigenframe the native three-slot sectional operator gives the
intrinsic scalar reaction. There is no doubling of its eigenvalues. -/
theorem scalarReaction_eq_sectionalTrace_of_ricciDiag
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : OrthonormalBasisAt g x b) (l₁ l₂ l₃ : ℝ)
    (hd : RicciDiagAt (metricRicciAt g x) (metricScalarAt g x) l₁ l₂ l₃ b) :
    let A := curvatureOperatorMatrixAt x b (metricAlgebraicCurvatureTensorAt g x)
    2 * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x ^ 2 =
      -2 * (A.trace ^ 2 - (A * A).trace) := by
  dsimp only
  rw [metricCurvatureOperatorMatrixAt_eq_diagonal_of_ricciDiag g x b hb l₁ l₂ l₃ hd,
    normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x b hb l₁ l₂ l₃ hd,
    hd.1]
  simp [curvatureOperatorDiagonal3, Matrix.diagonal_mul_diagonal, Matrix.trace,
    Fin.sum_univ_three, sec12Ric3, sec13Ric3, sec23Ric3, ricciEigenNormSq3,
    ricciEigenScalar3]
  ring

/-- Every actual three-dimensional metric admits a native orthonormal frame in
which the scalar reaction equals minus twice the sectional trace defect. -/
theorem exists_orthonormal_scalarReaction_eq_sectionalTrace
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace I x),
      OrthonormalBasisAt g x b ∧
      (let A := curvatureOperatorMatrixAt x b (metricAlgebraicCurvatureTensorAt g x)
       2 * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x ^ 2 =
         -2 * (A.trace ^ 2 - (A * A).trace)) := by
  obtain ⟨b, l, m, n, hb, hd⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  exact ⟨b, hb, scalarReaction_eq_sectionalTrace_of_ricciDiag g x b hb _ _ _ hd⟩

end RicciFlow.VolumeDichotomy
