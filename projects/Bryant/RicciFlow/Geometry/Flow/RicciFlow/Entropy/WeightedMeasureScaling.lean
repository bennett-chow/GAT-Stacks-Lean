/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Scaling

/-! # Canonical weighted measure under constant metric scaling

This is the actual measure identity used in the first normalization paragraph of
Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`.
-/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Scaling the actual metric and time by the same positive constant preserves
its canonical weighted measure, for every potential without regularity assumptions. -/
theorem perelmanWeightedMeasure_scaleMetric [SigmaCompactSpace M] :
  ∀ (g : SmoothRiemannianMetric I M) {c τ : ℝ} (hc : 0 < c), 0 < τ → ∀ f : M → ℝ,
  perelmanWeightedMeasure (riemannianVolumeMeasure I M (scaleMetric c hc g))
    (Module.finrank ℝ E) (c * τ) f =
  perelmanWeightedMeasure (riemannianVolumeMeasure I M g) (Module.finrank ℝ E) τ f := by
  intro g c τ hc hτ f
  ext s hs
  simp only [perelmanWeightedMeasure, withDensity_apply _ hs]
  exact setLIntegral_perelmanDensity_scaleMetric g hc hτ f s

end DifferentialGeometry.PDE.RicciFlow.Entropy
