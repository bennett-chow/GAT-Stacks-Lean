/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.RiemannianObservationMeasure

/-! Exact volume densities of the actual weighted ball observations. The
original subtype inclusion pushes the weighted ball probability to a finite
multiple of restricted Riemannian volume. Unit-ball normalization makes this
density independent of the observation radius. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted ball probability has the explicit finite volume density
under its original subtype inclusion. -/
theorem map_weighted_riemannianBallProbability_eq_smul_restrict
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) (w : ℝ≥0) :
    (((w • (riemannianBallProbability g hg o r hr).toFiniteMeasure :
      FiniteMeasure (riemannianClosedBallOf g o r)) :
      Measure (riemannianClosedBallOf g o r)).map Subtype.val) =
        (w / (riemannianVolumeMeasure I M g (riemannianBallOf g o r)).toNNReal) •
          (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o r) := by
  change (w • (riemannianBallProbability g hg o r hr :
    Measure (riemannianClosedBallOf g o r))).map Subtype.val = _
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    map_subtype_riemannianBallProbability, ProbabilityTheory.cond]
  change (w : ℝ≥0∞) •
    ((riemannianVolumeMeasure I M g (riemannianBallOf g o r))⁻¹ •
      (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o r)) =
    ((w / (riemannianVolumeMeasure I M g (riemannianBallOf g o r)).toNNReal : ℝ≥0) : ℝ≥0∞) •
      (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o r)
  rw [smul_smul]
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hne : (riemannianVolumeMeasure I M g (riemannianBallOf g o r)).toNNReal ≠ 0 :=
    ENNReal.toNNReal_ne_zero.mpr hmass
  rw [ENNReal.coe_div hne, ENNReal.coe_toNNReal hmass.2, div_eq_mul_inv]


/-- Unit-ball normalization gives the same density at every observation radius. -/
theorem map_unit_weighted_riemannianBallProbability_eq_smul_restrict
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) :
    let V := riemannianVolumeMeasure I M g
    (((((V (riemannianBallOf g o r) / V (riemannianBallOf g o 1)).toNNReal) •
      (riemannianBallProbability g hg o r hr).toFiniteMeasure :
        FiniteMeasure (riemannianClosedBallOf g o r)) :
        Measure (riemannianClosedBallOf g o r)).map Subtype.val) =
      (V (riemannianBallOf g o 1)).toNNReal⁻¹ • V.restrict (riemannianBallOf g o r) := by
  dsimp only
  rw [map_weighted_riemannianBallProbability_eq_smul_restrict]
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hne : (riemannianVolumeMeasure I M g (riemannianBallOf g o r)).toNNReal ≠ 0 :=
    ENNReal.toNNReal_ne_zero.mpr hmass
  rw [ENNReal.toNNReal_div]
  congr 1
  field_simp

end DifferentialGeometry
