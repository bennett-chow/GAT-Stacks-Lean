import Mathlib.Geometry.Manifold.WhitneyEmbedding
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

noncomputable section

open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

theorem nonempty_smoothRiemannianMetric_of_compactSpace : Nonempty (SmoothRiemannianMetric I M) := by
  obtain ⟨n, e, he, _, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨gE⟩ := DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := EuclideanSpace ℝ (Fin n))
  exact ⟨SmoothRiemannianMetric.pullback (I := I) gE e he hinj⟩

end IndexTheory.Geometry
