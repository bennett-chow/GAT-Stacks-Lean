import Continuation.SignatureRoughSobolev.All
import Continuation.SignatureHeatEquation.Native

/-! Positive-time actual Hodge heat has an ambient rough spectral H² preimage. -/
noncomputable section
open DifferentialGeometry IndexTheory.Analysis
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (f : (tensorL2AlternatingProjection g 2).range) {t : ℝ} (ht : 0 < t) :
    ∃ u : TensorHs g 0 2 2, tensorHsToL2 (tensorResolventL2_covariant_isCompactOperator g 2)
        (by norm_num : (0 : ℝ) ≤ 2) u = (twoFormHeatSemigroup g o t f).val := by
  have h := twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f
  rwa [hodgeLaplacianTwoFormL2_domain_eq_spectralH2] at h
