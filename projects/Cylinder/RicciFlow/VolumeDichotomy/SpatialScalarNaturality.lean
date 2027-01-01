/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SpatialScalarNoncollapse
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossModelNoncollapse

/-! # Genuine cross-model invariance of spatial scalar noncollapse -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)

/-- A genuine cross-model diffeomorphism preserves the actual scalar-controlled
ball condition and actual Riemannian volume, hence spatial noncollapse. -/
theorem SpatialScalarNoncollapse.pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) {κ : ℝ}
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (hnc : SpatialScalarNoncollapse g κ) :
    SpatialScalarNoncollapse (Diffeomorph.pullbackMetricCross g Φ) κ := by
  intro p r hr hscalar
  rw [riemannianBallOf_volume_pullbackMetricCross]
  rw [← hdim]
  apply hnc (Φ p) r hr
  intro y hy
  rw [← image_riemannianBallOf_pullbackMetricCross g Φ p r] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  simpa only [metricScalar_cross] using hscalar z hz

section InnerProduct
variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {H'' : Type*} [TopologicalSpace H'']
  {I' : ModelWithCorners ℝ E' H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P] [IsManifold I' ∞ P] [T2Space P] [SigmaCompactSpace P]

/-- The model-independent version is exactly the earlier shrinker-facing
condition when its model is an inner product space. -/
theorem spatialScalarNoncollapse_iff_scalarBallNoncollapse
    (g : SmoothRiemannianMetric I' P) (κ : ℝ) :
    SpatialScalarNoncollapse g κ ↔ ScalarBallNoncollapse g κ := Iff.rfl
end InnerProduct
end RicciFlow.VolumeDichotomy
