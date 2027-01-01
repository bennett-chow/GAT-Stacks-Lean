/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Riemannian Bochner integrals under cross-model diffeomorphisms

The integral is taken against the actual Riemannian volume measure. The identity
retains the totalized Bochner integral and needs no integrability assumption.
-/

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {E F H H' M N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Actual Riemannian change of variables for the full Bochner integral and cross-model pullback. -/
theorem integral_comp_pullbackMetricCross (g : SmoothRiemannianMetric J N)
    (Φ : M ≃ₘ⟮I, J⟯ N) (f : N → V) :
    (∫ x, f (Φ x) ∂riemannianVolumeMeasure I M (Diffeomorph.pullbackMetricCross g Φ)) =
      ∫ y, f y ∂riemannianVolumeMeasure J N g := by
  have he : MeasurableEmbedding (Φ.symm : N → M) :=
    Φ.symm.toHomeomorph.measurableEmbedding
  rw [riemannianVolumeMeasure_pullback_cross, he.integral_map]
  simp only [Φ.apply_symm_apply]

end DifferentialGeometry.Integral.Measure
