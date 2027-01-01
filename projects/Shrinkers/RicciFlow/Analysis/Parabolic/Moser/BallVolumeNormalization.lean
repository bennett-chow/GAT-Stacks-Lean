/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Positivity of the actual local volume normalization -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual open reference-ball volume is positive and finite when its
radius is positive and it lies in a compact closed ball. No lower Euclidean
volume estimate or noncollapsing hypothesis is used. -/
theorem riemannian_ball_volume_pos_of_compact_enclosure
    (q : SmoothRiemannianMetric I M) (o : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hK : IsCompact (riemannianClosedBallOf q o R)) :
    0 < (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r) := by
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isOpenPosMeasure q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hU : IsOpen (riemannianBallOf q o r) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const
  have ho : o ∈ riemannianBallOf q o r := by
    change riemannianEDistOf q o o < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hsub : riemannianBallOf q o r ⊆ riemannianClosedBallOf q o R :=
    fun _ hx => hx.le.trans (ENNReal.ofReal_le_ofReal hrR)
  exact ENNReal.toReal_pos (hU.measure_ne_zero μ ⟨o, ho⟩)
    (ne_of_lt ((measure_mono hsub).trans_lt hK.measure_lt_top))

end RicciFlow.Analysis.Parabolic
