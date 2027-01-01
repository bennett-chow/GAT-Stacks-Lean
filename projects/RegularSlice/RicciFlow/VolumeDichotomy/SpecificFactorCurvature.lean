/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SpecifiedBusemannFactor
import RicciFlow.VolumeDichotomy.NormedProductCurvatureRank
import RicciFlow.VolumeDichotomy.SpatialDiffeomorphFactorNoncollapse

/-! # Intrinsic curvature and volume of a specified smooth line-product factor -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
namespace SpecificMetricThreeFactor
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {Y : Type v} [MetricSpace Y] {g : SmoothRiemannianMetric I M}
attribute [local instance] SpecificMetricThreeFactor.metricSpace SpecificMetricThreeFactor.charted
  SpecificMetricThreeFactor.smooth SpecificMetricThreeFactor.sigmaCompact
variable (D : SpecificMetricThreeFactor g Y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The actual global isometric splitting is a local pullback of the ambient metric. -/
theorem local_metric :
    localPullMetric g D.product D.product.isLocalDiffeomorph =
      D.metric.prod (flatModelMetric ℝ) := by
  refine Eq.trans ?_ D.pullback
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  exact (localPullMetric_inner g D.product D.product.isLocalDiffeomorph x v w).trans
    (Diffeomorph.pullbackMetricCross_inner g D.product x v w).symm

omit [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The zero section tests the full curvature-operator sign on the specified factor. -/
theorem cone (x : D.Carrier)
    (hc : metricAlgebraicCurvatureTensorAt g (D.product (x, 0)) ∈
      algebraicCurvatureOperatorNonnegativeCone) :
    metricAlgebraicCurvatureTensorAt D.metric x ∈ algebraicCurvatureOperatorNonnegativeCone :=
  factor_cone_of_normed_product_chart (H := MorseModel 3) (K := ℝ) (H' := H)
    (E := MorseModel 3) (F := ℝ) (L := E) (M := D.Carrier)
    (N := ℝ) (P := M) (I := 𝓘(ℝ,MorseModel 3)) (J := 𝓘(ℝ,ℝ)) (B := I)
    D.metric (flatModelMetric ℝ) g D.product D.product.isLocalDiffeomorph
    D.local_metric (x, 0) hc

/-- Scalar agrees with the three-dimensional factor at every real coordinate. -/
theorem scalar_product (q : D.Carrier × ℝ) : metricScalarAt g (D.product q) =
    metricScalarAt D.metric q.1 := by
  rw [← metricScalarAt_localPull g D.product D.product.isLocalDiffeomorph q,D.local_metric,
    metricScalarAt_productMetric,metricScalarAt_eq_zero_of_finrank_le_one (flatModelMetric ℝ)
      (by simp),add_zero]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The positive-scalar rank criterion for this particular product factor. -/
theorem rank_one_iff (q : D.Carrier × ℝ)
    (hc : metricAlgebraicCurvatureTensorAt g (D.product q) ∈
      algebraicCurvatureOperatorNonnegativeCone)
    (hp : 0 < metricScalarAt g (D.product q)) :
    nativeMetricCurvatureRank D.metric q.1 = 1 ↔
      curvDerivNorm 0 g (D.product q) = metricScalarAt g (D.product q) :=
  normed_factor_rank_one_iff_ambient_norm (H := MorseModel 3) (K := ℝ) (H' := H)
    (E := MorseModel 3) (F := ℝ) (L := E) (M := D.Carrier)
    (N := ℝ) (P := M) (I := 𝓘(ℝ,MorseModel 3)) (J := 𝓘(ℝ,ℝ)) (B := I)
    D.metric (flatModelMetric ℝ) g D.product D.product.isLocalDiffeomorph
    D.local_metric q (by simp [MorseModel]) (by simp) hc hp

/-- All-scale spatial noncollapse descends to the identified three-manifold. -/
theorem noncollapse [SigmaCompactSpace M] (hdim : Module.finrank ℝ E = 4) {η : ℝ}
    (h : SpatialScalarNoncollapse g η) : SpatialScalarNoncollapse D.metric (η/2) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact spatialScalarNoncollapse_of_diffeomorph_product_flat_real g D.metric D.product D.pullback
    (by simp [hdim,MorseModel]) h

end SpecificMetricThreeFactor
end RicciFlow.VolumeDichotomy
