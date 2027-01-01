import IndexTheory.Hodge.SmoothHodgeGreen
import IndexTheory.Hodge.HodgeLaplacianCommutation

/-! # The actual smooth Green operator commutes with the differentials

These laws follow from uniqueness of the Green solution and the geometric
adjoint identities, with the zero-degree endpoint already part of the operators.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The actual harmonic projection annihilates exact forms in every positive degree. -/
theorem smoothHodgeProjection_exteriorDerivative (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    smoothHodgeProjection g (k + 1) (exteriorDerivative α) = 0 := by
  apply (metricFormL2Inner_self_eq_zero g _).mp
  have hδ := ((metricHodgeLaplacian_succ_eq_zero_iff g k _).mp
    (metricHodgeLaplacian_projection g (k + 1) (exteriorDerivative α))).2
  rw [smoothHodgeProjection_pairing, smoothHodgeProjection_idem,
    metricFormL2Inner_exteriorDerivative, hδ, metricFormL2Inner_zero_right]

/-- The actual harmonic projection annihilates coexact forms, including degree zero. -/
theorem smoothHodgeProjection_metricCodifferential
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M (k + 1)) :
    smoothHodgeProjection g k (metricCodifferential g k α) = 0 := by
  apply (metricFormL2Inner_self_eq_zero g _).mp
  have hd := exteriorDerivative_eq_zero_of_metricHodgeLaplacian_eq_zero g k _
    (metricHodgeLaplacian_projection g k (metricCodifferential g k α))
  rw [smoothHodgeProjection_pairing, smoothHodgeProjection_idem,
    metricFormL2Inner_symm, ← metricFormL2Inner_exteriorDerivative,
    hd, metricFormL2Inner_zero_left]

/-- Adjacent-degree smooth Green operators commute with the existing exterior derivative. -/
theorem smoothHodgeGreen_exteriorDerivative (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    smoothHodgeGreen g (k + 1) (exteriorDerivative α) =
      exteriorDerivative (smoothHodgeGreen g k α) := by
  symm
  apply smoothHodgeGreen_unique g (k + 1) (exteriorDerivative α)
  · rw [metricHodgeLaplacian_exteriorDerivative, metricHodgeLaplacian_green,
      smoothHodgeProjection_exteriorDerivative, sub_zero]
    have hd := exteriorDerivative_eq_zero_of_metricHodgeLaplacian_eq_zero g k _
      (metricHodgeLaplacian_projection g k α)
    change (exteriorDerivativeLinearMap k) (α - smoothHodgeProjection g k α) = _
    rw [map_sub]
    change exteriorDerivative α - exteriorDerivative (smoothHodgeProjection g k α) = _
    rw [hd, sub_zero]
  · exact smoothHodgeProjection_exteriorDerivative g k _

/-- Adjacent-degree smooth Green operators commute with the actual codifferential. -/
theorem smoothHodgeGreen_metricCodifferential
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M (k + 1)) :
    smoothHodgeGreen g k (metricCodifferential g k α) =
      metricCodifferential g k (smoothHodgeGreen g (k + 1) α) := by
  symm
  apply smoothHodgeGreen_unique g k (metricCodifferential g k α)
  · rw [metricHodgeLaplacian_metricCodifferential, metricHodgeLaplacian_green,
      smoothHodgeProjection_metricCodifferential, map_sub]
    have hδ := ((metricHodgeLaplacian_succ_eq_zero_iff g k _).mp
      (metricHodgeLaplacian_projection g (k + 1) α)).2
    rw [hδ]
  · exact smoothHodgeProjection_metricCodifferential g k _

end IndexTheory
