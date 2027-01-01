/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.FlatFactorCurvatureRank
import RicciFlow.VolumeDichotomy.CenteredFactorRank
import RicciFlow.VolumeDichotomy.RankOneNativeMaximum
import RicciFlow.VolumeDichotomy.FlatLineCurvatureCone
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Curvature rank in overlapping three-dimensional product charts -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E F L H K H' M N P : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {B : ModelWithCorners ℝ L H'}
  [I.Boundaryless] [J.Boundaryless] [B.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [TopologicalSpace P] [ChartedSpace H' P] [IsManifold B ∞ P] [T2Space P]

omit [I.Boundaryless] in
/-- At a point of the three-dimensional nonnegative curvature cone, the
scalar is nonnegative and vanishes precisely when the curvature rank is zero. -/
theorem curvature_rank_zero_iff_scalar_zero
    (g : SmoothRiemannianMetric I M) (q : M) (hdim : Module.finrank ℝ E = 3)
    (hc : metricAlgebraicCurvatureTensorAt g q ∈ algebraicCurvatureOperatorNonnegativeCone) :
    0 ≤ metricScalarAt g q ∧ (nativeMetricCurvatureRank g q = 0 ↔ metricScalarAt g q = 0) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨b,hb⟩ := exists_orthonormalBasisAt g q hdim
  let A := metricAlgebraicCurvatureTensorAt g q
  let B := traceNormalizedCurvatureOperatorMatrixAt q b A
  have hB : B.PosSemidef :=
    traceNormalizedCurvatureOperatorMatrixAt_posSemidef_of_mem_nonnegativeCone q b A hc
  have htrace : B.trace = metricScalarAt g q :=
    traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt g q b hb
  have hrank : nativeMetricCurvatureRank g q = B.rank :=
    curvatureOperatorImageAt_finrank_eq_traceNormalized_matrix_rank g q b hb A
  have he := traceNormalizedCurvatureOperatorMatrixAt_isHermitian q b A
  have ht : B.trace = ∑ i : Fin (Fintype.card (Fin 3)), he.eigenvalues₀ i := by
    rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues he]
    simpa using! DifferentialGeometry.Analysis.Convex.sum_eigenvalues_eq_sum_eigenvalues₀ B he
  refine ⟨htrace ▸ Finset.sum_nonneg (fun i _ => hB.diag_nonneg (i := i)),?_,?_⟩
  · intro h
    rw [← htrace,ht]
    exact Finset.sum_eq_zero (fun i _ => he.eigenvalues₀_eq_zero_of_rank_eq_zero (hrank ▸ h) i)
  · intro h
    rw [hrank,hB.trace_eq_zero_iff.mp (htrace.trans h),Matrix.rank_zero]

/-- Rank capped at two, written in ambient metric invariants. It distinguishes
the flat case, rank one, and all larger ranks without choosing a product frame. -/
def rankUpToTwo (s n : ℝ) : ℕ := if s = 0 then 0 else if n = s then 1 else 2

/-- In an actual local flat-line product, the ambient scalar and curvature norm
compute the capped rank of the three-dimensional factor. -/
theorem rankUpToTwo_eq_product_factor
    (g : SmoothRiemannianMetric I M) (k : SmoothRiemannianMetric J N)
    (G : SmoothRiemannianMetric B P) (φ : M × N → P) (hφ : IsLocalDiffeomorph (I.prod J) B ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod k) (q : M × N)
    (hdim : Module.finrank ℝ E = 3) (hline : Module.finrank ℝ F ≤ 1)
    (hc : metricAlgebraicCurvatureTensorAt G (φ q) ∈ algebraicCurvatureOperatorNonnegativeCone) :
    rankUpToTwo (metricScalarAt G (φ q)) (curvDerivNorm 0 G (φ q)) =
      min (nativeMetricCurvatureRank g q.1) 2 := by
  have hs : metricScalarAt G (φ q) = metricScalarAt g q.1 := by
    rw [← metricScalarAt_localPull G φ hφ q,hprod,metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one k hline,add_zero]
  have h := curvature_rank_zero_iff_scalar_zero g q.1 hdim
    (factor_cone_of_product_chart g k G φ hφ hprod q hc)
  rw [← hs] at h
  by_cases hz : metricScalarAt G (φ q) = 0
  · simp [rankUpToTwo,hz,h.2.mpr hz]
  · have hp := lt_of_le_of_ne h.1 (Ne.symm hz)
    have h₁ := factor_rank_one_iff_ambient_norm g k G φ hφ hprod q hdim hline hc hp
    by_cases he : curvDerivNorm 0 G (φ q) = metricScalarAt G (φ q)
    · simp [rankUpToTwo,hz,he,h₁.mpr he]
    · have hr₀ := mt h.2.mp hz
      have hr₁ := mt h₁.mp he
      simp [rankUpToTwo,hz,he,min_eq_right (show 2 ≤ nativeMetricCurvatureRank g q.1 by omega)]

end RicciFlow.VolumeDichotomy
