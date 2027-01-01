/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpatialScalarNaturality
import RicciFlow.VolumeDichotomy.SpatialProductNoncollapse
import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness

/-! # Spatial noncollapse of an honest global smooth line-product factor -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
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
  [T2Space N] [SigmaCompactSpace N]

/-- Actual global product metric identity transfers spatial noncollapse to the
honest factor, with only a factor two loss. It is valid for different models. -/
theorem spatialScalarNoncollapse_of_diffeomorph_product_real
    (g : SmoothRiemannianMetric J N) (h : SmoothRiemannianMetric I M)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J⟯ N)
    (hmetric : Diffeomorph.pullbackMetricCross g Φ = h.prod (euclideanMetric (E := ℝ)))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1) {κ : ℝ}
    (hnc : SpatialScalarNoncollapse g κ) : SpatialScalarNoncollapse h (κ/2) := by
  have hproduct := SpatialScalarNoncollapse.pullbackMetricCross g Φ
    (by simpa only [Module.finrank_prod,Module.finrank_self] using hdim) hnc
  rw [hmetric] at hproduct
  exact spatialScalarNoncollapse_of_product_real h hproduct

/-- The same transfer in the exact flat-model convention used by the Busemann
splitting construction. -/
theorem spatialScalarNoncollapse_of_diffeomorph_product_flat_real
    (g : SmoothRiemannianMetric J N) (h : SmoothRiemannianMetric I M)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J⟯ N)
    (hmetric : Diffeomorph.pullbackMetricCross g Φ = h.prod (flatModelMetric ℝ))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E + 1) {κ : ℝ}
    (hnc : SpatialScalarNoncollapse g κ) : SpatialScalarNoncollapse h (κ/2) := by
  have hflat : flatModelMetric ℝ = euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  exact spatialScalarNoncollapse_of_diffeomorph_product_real g h Φ
    (hmetric.trans (congrArg (fun k : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ => h.prod k) hflat))
    hdim hnc
end RicciFlow.VolumeDichotomy
