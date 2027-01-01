import IndexTheory.Geometry.HodgeLaplacian
import IndexTheory.Tensor.FormDimensionZero

/-! # Dimension and degree endpoints of the geometric Hodge Laplacian -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- In dimension zero every successor-indexed codifferential is the zero map. -/
theorem metricCodifferential_eq_zero_of_model_finrank_zero
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 0) (k : ℕ) :
    metricCodifferential g k = 0 := by
  ext α
  rw [differentialForm_eq_zero_of_model_finrank_zero hd (Nat.succ_pos k) α, map_zero]
  rfl

/-- All actual forms are harmonic in dimension zero, including arbitrary
functions on the finite set of components of a compact manifold. -/
theorem metricHodgeLaplacian_eq_zero_of_model_finrank_zero [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 0) (k : ℕ) :
    metricHodgeLaplacian g k = 0 := by
  ext α
  cases k with
  | zero =>
    rw [metricHodgeLaplacian_zero_apply, metricCodifferential_eq_zero_of_model_finrank_zero g hd]
    rfl
  | succ k =>
    rw [metricHodgeLaplacian_succ_apply, metricCodifferential_eq_zero_of_model_finrank_zero g hd,
      metricCodifferential_eq_zero_of_model_finrank_zero g hd]
    simp only [LinearMap.zero_apply, add_zero]
    have hz : exteriorDerivative (0 : DifferentialForm I M k) = 0 :=
      (exteriorDerivativeLinearMap k).map_zero
    rw [hz]

/-- The harmonic kernel in dimension zero is all actual smooth forms. -/
theorem metricHodgeLaplacian_ker_eq_top_of_model_finrank_zero [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 0) (k : ℕ) :
    (metricHodgeLaplacian g k).ker = ⊤ := by
  rw [metricHodgeLaplacian_eq_zero_of_model_finrank_zero g hd, LinearMap.ker_zero]

/-- Compactness supplies finite-dimensionality at the zero-dimensional endpoint
without a positive-dimension analytic assumption. -/
theorem finiteDimensional_harmonicForms_of_model_finrank_zero
    [CompactSpace M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 0) (k : ℕ) :
    FiniteDimensional ℝ (metricHodgeLaplacian g k).ker := by
  let := finiteDimensional_forms_of_model_finrank_zero (I := I) (M := M) hd k
  infer_instance

/-- Above the dimension, the actual harmonic space is the zero vector space. -/
theorem subsingleton_harmonicForms_of_finrank_lt [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {k : ℕ} (hk : Module.finrank ℝ E < k) :
    Subsingleton (metricHodgeLaplacian g k).ker := by
  refine ⟨fun α β => Subtype.ext ?_⟩
  rw [DifferentialForm.eq_zero_of_finrank_lt (α : DifferentialForm I M k) hk,
    DifferentialForm.eq_zero_of_finrank_lt (β : DifferentialForm I M k) hk]

/-- On positive top degree the outgoing differential term vanishes, so the
Laplacian is the actual exact component `dδ`. -/
theorem metricHodgeLaplacian_top_apply [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (hk : Module.finrank ℝ E = k + 1) (α : DifferentialForm I M (k + 1)) :
    metricHodgeLaplacian g (k + 1) α = exteriorDerivative (metricCodifferential g k α) := by
  rw [metricHodgeLaplacian_succ_apply, exteriorDerivative_eq_zero_of_finrank α hk,
    map_zero, add_zero]

end IndexTheory
