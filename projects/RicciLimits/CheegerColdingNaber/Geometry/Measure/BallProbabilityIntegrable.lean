/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability


/-! Integrability under canonical normalized ball volume. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Operator Geometry.Connection
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- Integrability for actual volume passes to the canonical compact ball
probability through restriction, normalization, and subtype inclusion. -/
theorem integrable_ballProbability_of_integrable
    {G : Type*} [NormedAddCommGroup G]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → G}
    (hf : Integrable f (riemannianVolumeMeasure I M g)) :
    Integrable (fun x : riemannianClosedBallOf g o R => f x)
      (riemannianBallProbability g hg o R hR : Measure _) := by
  have hK : MeasurableSet (riemannianClosedBallOf g o R) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  apply (MeasurableEmbedding.subtype_coe hK).integrable_map_iff.mp
  rw [map_subtype_riemannianBallProbability]
  simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using
    (hf.integrableOn (s := riemannianBallOf g o R)).to_average
end DifferentialGeometry
