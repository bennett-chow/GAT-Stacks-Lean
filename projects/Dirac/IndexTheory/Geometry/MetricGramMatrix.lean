import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Gram matrices and inverse metric coefficients in arbitrary tangent bases -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Matrix
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual Gram matrix in every basis is positive definite. -/
theorem basisMetricGram_det_pos
    (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I x)) :
    0 < (Matrix.of (fun i j => g.inner x (b i) (b j))).det := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change 0 < (Matrix.gram ℝ b).det
  exact (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).det_pos

/-- The inverse appearing in the coordinate expression is the actual matrix
inverse of the supplied metric Gram matrix. -/
theorem metricInverseInBasis_matrix_inv
    (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I x)) :
    let A : Matrix ι ι ℝ := Matrix.of (fun i j => g.inner x (b i) (b j))
    MetricInverseInBasis g x b (fun i j => A⁻¹ i j) := by
  dsimp only
  let A : Matrix ι ι ℝ := Matrix.of (fun i j => g.inner x (b i) (b j))
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt (basisMetricGram_det_pos g x b))
  intro i j
  constructor
  · simpa only [Matrix.mul_apply, Matrix.one_apply, A, Matrix.of_apply] using
      congrArg (fun B => B i j) (Matrix.nonsing_inv_mul A hu)
  · simpa only [Matrix.mul_apply, Matrix.one_apply, A, Matrix.of_apply] using
      congrArg (fun B => B i j) (Matrix.mul_nonsing_inv A hu)

end IndexTheory
