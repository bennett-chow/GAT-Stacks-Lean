/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Volume.DiffeomorphVolume

/-! # Smooth metric isometries preserve the actual Riemannian volume measure

This uses the pinned measure naturality theorem for the actual pulled-back
metric. The measure is unoriented Riemannian volume, so orientation reversal
does not require a separate case.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine smooth diffeomorphism preserving the metric under its actual
derivative preserves the actual Riemannian volume measure. -/
theorem measurePreserving_riemannianVolume_of_metric_isometry
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (hmetric : ∀ x v w,
      g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w) :
    MeasurePreserving Φ (riemannianVolumeMeasure I M g) (riemannianVolumeMeasure I M g) := by
  have he : Diffeomorph.pullbackMetric g Φ = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact hmetric x v w
  simpa only [he] using
    Geometry.Riemannian.VolumeComparison.measurePreserving_riemannianVolume_pullback g Φ

end DifferentialGeometry.Integral.Measure
