import Continuation.SignatureScalarCurvature.All
import Continuation.SignatureMetricHodge.MetricComparison

/-! Exact original-object compatibility, native norms and scalar normalization consumers. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricTensor0S g x = metricTensorField g x := metricTensor0S_eq_metricTensorField g x

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricTracePair0SAt g (metricTensorField g x) = (Module.finrank ℝ E : ℝ) := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [metricTracePair0SAt_eq_sum_orthonormalBasis g x b.toBasis hb]
  simp [metricTensorField_apply, vec2, hb, TauCeti.finrank_tangentSpace]

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt g x = metricTracePair0SAt g (metricRicciAt g x) :=
  metricScalarAt_def g x

example [T2Space M] (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    metricRicci g x (vec2 u v) = metricRicci g x (vec2 v u) := by
  simpa only [metricRicci_apply] using metricRicciAt_symm g x u v

example [T2Space M] (g : SmoothRiemannianMetric I M) :
    ContMDiff I 𝓘(ℝ) ∞ (metricScalarAt g) := metricScalar_smooth g

private theorem scalar_low_dimension [T2Space M] (g : SmoothRiemannianMetric I M)
    (h : Module.finrank ℝ E ≤ 1) (x : M) : metricScalarAt g x = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [metricScalarAt_eq_scalarCurvature, Bundle.ContMDiffRiemannianMetric.scalarCurvature_def]
  exact _root_.CovariantDerivative.scalarCurvature_eq_zero_of_ricciTensor_eq_zero _ x
    (_root_.CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one _ x h)

example (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm
end Real

example (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (x : ℝ) : metricScalarAt g x = 0 :=
  scalar_low_dimension g (by simp) x

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (x : Fin 0 → ℝ) : metricScalarAt g x = 0 :=
  scalar_low_dimension g (by simp) x

section Four
open IndexTheory IndexTheory.MetricCurvature4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricScalarAt g x = CurvatureCoordinates4.scalar (coefficients g x b) :=
  scalar_eq_coordinates g x b hb

example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (κ : ℝ)
    (hR : ∀ X Y Z W : TangentSpace 𝓘(ℝ, Euclidean4) x,
      metricRm04At g x (vec4 X Y Z W) =
        κ * (g.inner x Y Z * g.inner x W X - g.inner x X Z * g.inner x W Y)) :
    metricScalarAt g x = 12 * κ := by
  rw [metricScalarAt_eq_sum_orthonormalBasis g x b hb]
  simp_rw [metricRicciAt_eq_sum_orthonormalBasis g x b hb, hR, hb]
  norm_num [Fin.sum_univ_succ]
  ring
end Four
