/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.ReferenceMeasureNormalization
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.NormalizedProduct

/-! Conditional reference measures are independent of positive constant volume
normalization, even when the original total volume is infinite. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive constant rescaling of reference volume cancels in every
conditional measure. No finiteness of the whole manifold is needed. -/
theorem renormalizedRiemannianVolume_cond (g : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) (A : Set M) :
    (renormalizedRiemannianVolume g c)[|A] = (riemannianVolumeMeasure I M g)[|A] := by
  apply ProbabilityTheory.cond_eq_of_restrict_eq_smul _ _ A
    (c := ENNReal.ofReal c⁻¹)
    (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc)) ENNReal.ofReal_ne_top
  exact Measure.restrict_smul _ _ _

end CheegerJiangNaber
