/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpatialCoverNoncollapse
import RicciFlow.VolumeDichotomy.SpatialScalarNaturality
import RicciFlow.VolumeDichotomy.SpatialProductNoncollapse

/-! # Spatial noncollapse of an honest universal-cover product factor -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian.Topology
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [SecondCountableTopology N]
  [LocallyPathConnectedSpace N] [SemilocallySimplyConnectedSpace N] [Inhabited N]

/-- A genuine universal-cover splitting into a base and a Euclidean line
transfers actual scalar spatial noncollapse to the base. This is slice-wise and
therefore does not presuppose an ordinary global flow. -/
theorem spatialScalarNoncollapse_of_universalCover_product_real
    (g : SmoothRiemannianMetric J N) (h : SmoothRiemannianMetric I M)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J⟯ UniversalCover N)
    (hmetric : Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := J) g) Φ =
      h.prod (euclideanMetric (E := ℝ)))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1) {κ : ℝ}
    (hnc : SpatialScalarNoncollapse g κ) : SpatialScalarNoncollapse h (κ/2) := by
  have hcover := SpatialScalarNoncollapse.universalCover g hnc
  have hproduct := SpatialScalarNoncollapse.pullbackMetricCross
    (UniversalCover.liftedMetric (I := J) g) Φ
    (by simpa only [Module.finrank_prod,Module.finrank_self] using hdim) hcover
  rw [hmetric] at hproduct
  exact spatialScalarNoncollapse_of_product_real h hproduct

end RicciFlow.VolumeDichotomy
