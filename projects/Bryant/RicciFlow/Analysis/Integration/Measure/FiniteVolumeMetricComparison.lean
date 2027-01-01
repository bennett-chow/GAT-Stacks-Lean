/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

/-! # Actual finite set volumes under local metric comparison -/
noncomputable section
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual real volume of a finite measurable set obeys the determinant
comparison factor. The metric comparison is needed only on that set. -/
theorem volumeReal_le_of_local_metric_comparison
    (q g : SmoothRiemannianMetric I M) {A : Set M} (hA : MeasurableSet A)
    (hfinite : riemannianVolumeMeasure I M q A ≠ ⊤) {Λ : ℝ} (hΛ : 0 < Λ)
    (hmetric : ∀ x ∈ A, ∀ v : TangentSpace I x,
      g.inner x v v ≤ Λ * q.inner x v v) :
    (riemannianVolumeMeasure I M g).real A ≤ Real.sqrt (Λ ^ Module.finrank ℝ E) *
      (riemannianVolumeMeasure I M q).real A := by
  have hm := Measure.le_iff.mp (volumeMeasure_restrict_le q g hΛ hA hmetric) univ
    MeasurableSet.univ
  simp only [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at hm
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Measure.real]
    using hr

end RicciFlow.Analysis.Integration.Measure
