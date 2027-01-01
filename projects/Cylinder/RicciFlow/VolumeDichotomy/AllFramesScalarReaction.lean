import RicciFlow.VolumeDichotomy.ActualThreeDimensionalReaction

/-! # Scalar reaction in every orthonormal sectional frame -/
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

private theorem trace_pair_orthogonal_conjugate
    (A O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O * Oᵀ = 1) :
    (Oᵀ * A * O).trace = A.trace ∧
      ((Oᵀ * A * O) * (Oᵀ * A * O)).trace = (A * A).trace := by
  constructor
  · rw [Matrix.trace_mul_cycle, hO, Matrix.one_mul]
  · have hm : (Oᵀ * A * O) * (Oᵀ * A * O) = Oᵀ * (A * A) * O := by
      calc
        _ = Oᵀ * A * (O * Oᵀ) * A * O := by noncomm_ring
        _ = _ := by rw [hO]; simp [Matrix.mul_assoc]
    rw [hm, Matrix.trace_mul_cycle, hO, Matrix.one_mul]

/-- The intrinsic scalar reaction identity holds in every native orthonormal
three-frame, with the sectional operator counted once. -/
theorem scalarReaction_eq_sectionalTrace_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : OrthonormalBasisAt g x b) :
    let A := curvatureOperatorMatrixAt x b (metricAlgebraicCurvatureTensorAt g x)
    2 * normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x ^ 2 =
      -2 * (A.trace ^ 2 - (A * A).trace) := by
  obtain ⟨e, he, hid⟩ := exists_orthonormal_scalarReaction_eq_sectionalTrace g x hdim
  let O := bivectorFrameChangeMatrix g e b
  let A := curvatureOperatorMatrixAt x e (metricAlgebraicCurvatureTensorAt g x)
  have hO : O * Oᵀ = 1 :=
    bivectorFrameChangeMatrix_mul_transpose_of_orthonormal g e b he hb
  have hconj : curvatureOperatorMatrixAt x b (metricAlgebraicCurvatureTensorAt g x) =
      Oᵀ * A * O := by
    simpa only [A, O, tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt] using
      tensor04CurvatureOperatorMatrixAt_conj_of_orthonormal g e b he
        (metricAlgebraicCurvatureTensorAt g x)
  dsimp only
  rw [hconj, (trace_pair_orthogonal_conjugate A O hO).1,
    (trace_pair_orthogonal_conjugate A O hO).2]
  exact hid

end RicciFlow.VolumeDichotomy
