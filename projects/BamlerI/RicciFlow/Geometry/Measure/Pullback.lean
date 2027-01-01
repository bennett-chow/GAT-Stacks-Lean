/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-!
# Volume preservation for the actual pullback metric
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.Diffeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A diffeomorphism preserves the actual volume of its pullback metric. -/
theorem measurePreserving_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (e : M ≃ₘ⟮I, J⟯ N) :
    MeasurePreserving e
      (riemannianVolumeMeasure (I := I) (M := M) (pullbackMetricCross g e))
      (riemannianVolumeMeasure (I := J) (M := N) g) := by
  refine ⟨e.contMDiff.continuous.measurable, ?_⟩
  rw [riemannianVolumeMeasure_pullback_cross,
    Measure.map_map e.contMDiff.continuous.measurable e.symm.contMDiff.continuous.measurable]
  have he : (e : M → N) ∘ (e.symm : N → M) = id := by
    funext x
    exact e.apply_symm_apply x
  rw [he, Measure.map_id]
end DifferentialGeometry.Diffeomorph
