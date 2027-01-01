/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.RankOneSliceScalarBound
import RicciFlow.VolumeDichotomy.ProductScalarDifferential

/-! Actual ambient four-dimensional curvature estimates and noncollapse
bound the scalar curvature of its specified rank-one three-factor and hence
of the ambient slice. The cover and surface estimates are constructed
internally; the only surface literature input is Cohn--Vossen. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
universe uH uM uK uN
namespace RicciFlow.VolumeDichotomy
variable {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel 3) H}
  [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type uK} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- Bounded scalar curvature on an actual four-dimensional line product,
from its ambient curvature jet, ambient spatial noncollapse, and the actual
rank-one parallel-kernel geometry of the complete three-factor. -/
theorem rankOne_ambient_slice_scalar_bounded
    (G : SmoothRiemannianMetric J N) (g : SmoothRiemannianMetric I M)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J⟯ N)
    (hmetric : Diffeomorph.pullbackMetricCross G Φ = g.prod (flatModelMetric ℝ))
    (hdim : Module.finrank ℝ F = 4) (hg : RiemannianMetricComplete g)
    (hpositive : ∀ x, ∀ a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      0 ≤ (twoFormMetricData g x).inner
        (curvatureOperatorEndomorphismAt g x (metricAlgebraicCurvatureTensorAt g x) a) a)
    (hrank : ∀ x, Module.finrank ℝ
      (curvatureOperatorImageAt g x (metricAlgebraicCurvatureTensorAt g x)) = 1)
    (hkernel : IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt g x (metricAlgebraicCurvatureTensorAt g x)))
    {κ : ℝ} (hκ : 0 < κ) (hnc : SpatialScalarNoncollapse G κ)
    (C : ℝ) (hRm : ∀ x, curvDerivNorm 1 G x ≤ C * (metricScalarAt G x) ^ ((3 : ℝ) / 2))
    (hCV : CohnVossenSurfaceStatement.{uM}) :
    ∃ B : ℝ, (∀ x, metricScalarAt g x ≤ B) ∧ (∀ y, metricScalarAt G y ≤ B) := by
  have hpos : ∀ x, 0 < metricScalarAt g x := fun x =>
    metricScalarAt_pos_of_curvatureOperator_rank_one g x (hpositive x) (hrank x)
  have hgrad := spatialScalarDifferentialBound_of_ambient_product_curvature
    G g Φ hmetric hpos C hRm
  have hnc3 : SpatialScalarNoncollapse g (κ/2) :=
    spatialScalarNoncollapse_of_diffeomorph_product_flat_real G g Φ hmetric
      (by simpa [DifferentialGeometry.Topology.Morse.MorseModel] using hdim) hnc
  obtain ⟨B,hB⟩ := rankOne_slice_scalar_bounded_of_scalar_differential g hg
    hpositive hrank hkernel (half_pos hκ) hnc3 (le_max_left _ _) hgrad hCV
  exact ⟨B,hB,scalar_bounded_of_diffeomorph_product_flat_real G g Φ hmetric B hB⟩
end RicciFlow.VolumeDichotomy
