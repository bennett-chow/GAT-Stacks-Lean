/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Absolute continuity of actual normalized Riemannian observations. Any
nonnegative finite volume weight multiplying the canonical ball probability
pushes through its original subtype inclusion to a volume-absolutely-continuous
measure. This includes the unit-ball normalization used in the measured
exhaustion. -/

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

/-- Every finite scalar multiple of the actual ball probability pushes forward
to a measure absolutely continuous with respect to the original volume. -/
theorem map_weighted_riemannianBallProbability_absolutelyContinuous
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r : ℝ} (hr : 0 < r) (w : ℝ≥0) :
    (((w • (riemannianBallProbability g hg o r hr).toFiniteMeasure :
      FiniteMeasure (riemannianClosedBallOf g o r)) :
      Measure (riemannianClosedBallOf g o r)).map Subtype.val) ≪
        riemannianVolumeMeasure I M g := by
  change (w • (riemannianBallProbability g hg o r hr :
    Measure (riemannianClosedBallOf g o r))).map Subtype.val ≪ _
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    map_subtype_riemannianBallProbability]
  exact ProbabilityTheory.cond_absolutelyContinuous.smul_left w

end DifferentialGeometry
