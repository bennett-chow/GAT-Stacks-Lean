import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # The original donor metric abbreviation and metric coframes

The metric abbreviation has the same literal underlying structure as Integration.
The norm constructions preserve the existing tangent topology and real module.
-/

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]

abbrev SmoothRiemannianMetric
    (I : ModelWithCorners Real E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M -> Type _)

end DifferentialGeometry

open Bundle
open scoped Manifold ContDiff
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
open DifferentialGeometry


/-- The tangent-fiber norm determined by the chosen smooth metric, preserving
the existing topology and real module. -/
@[instance_reducible]
def metricTangentNormedAddCommGroup (g : SmoothRiemannianMetric I M) (x : M) :
    NormedAddCommGroup (TangentSpace I x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x

/-- The chosen metric as an actual tangent-fiber inner product. -/
@[instance_reducible]
def metricTangentInnerProductSpace (g : SmoothRiemannianMetric I M) (x : M) :
    letI := metricTangentNormedAddCommGroup g x
    InnerProductSpace ℝ (TangentSpace I x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change @InnerProductSpace ℝ (TangentSpace I x) _
    (Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      x).toSeminormedAddCommGroup
  infer_instance


/-- A coframe orthonormal for `g`, independent of any ambient model metric. -/
abbrev MetricTangentCoframe (g : SmoothRiemannianMetric I M) (x : M) :=
  letI := metricTangentNormedAddCommGroup g x
  letI := metricTangentInnerProductSpace g x
  TangentSpace I x ≃ₗᵢ[ℝ] E

omit [FiniteDimensional ℝ E] in
/-- Forget metric norms while retaining the original tangent topology. -/
def MetricTangentCoframe.toContinuousLinearEquiv (g : SmoothRiemannianMetric I M)
    {x : M} (q : MetricTangentCoframe g x) : TangentSpace I x ≃L[ℝ] E := by
  letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact {
    toLinearEquiv := q.toLinearEquiv
    continuous_toFun := q.continuous
    continuous_invFun := q.symm.continuous }

omit [FiniteDimensional ℝ E] in
@[simp] theorem MetricTangentCoframe.inner_symm_continuousLinearEquiv
    (g : SmoothRiemannianMetric I M) {x : M} (q : MetricTangentCoframe g x) (u v : E) :
    g.inner x ((q.toContinuousLinearEquiv g).symm u)
      ((q.toContinuousLinearEquiv g).symm v) = inner ℝ u v := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact q.symm.inner_map_map u v

omit [FiniteDimensional ℝ E] in
@[simp] theorem MetricTangentCoframe.inner_symm (g : SmoothRiemannianMetric I M)
    {x : M} (q : MetricTangentCoframe g x) (u v : E) :
    letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
    letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
    g.inner x (q.symm u) (q.symm v) = inner ℝ u v := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact q.symm.inner_map_map u v

end
end IndexTheory.Index
