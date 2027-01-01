/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-! # Actual change of Riemannian volume on measurable sets -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Integration
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restricting actual Riemannian volume to a measurable set preserves the
exact density change formula, without a boundary-null assumption. -/
theorem setIntegral_volumeDensity
    (q g : SmoothRiemannianMetric I M) (f : M → ℝ) {S : Set M} (hS : MeasurableSet S) :
    (∫ x in S, f x ∂riemannianVolumeMeasure I M g) =
      ∫ x in S, riemannianVolumeDensity q g x * f x ∂riemannianVolumeMeasure I M q := by
  rw [← integral_indicator hS, ← integral_indicator hS,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx, smul_eq_mul]

end RicciFlow.Analysis.Integration
