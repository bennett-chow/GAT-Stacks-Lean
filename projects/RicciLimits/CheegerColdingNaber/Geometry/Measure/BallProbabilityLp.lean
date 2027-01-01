/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability


/-! Lp membership under canonical normalized ball volume. -/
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


/-- Every global Lp function restricts to the canonical normalized compact
ball probability. The normalization factor is finite by positive ball volume. -/
theorem memLp_ballProbability_of_memLp
    {G : Type*} [NormedAddCommGroup G]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → G} {p : ℝ≥0∞}
    (hf : MemLp f p (riemannianVolumeMeasure I M g)) :
    MemLp (fun x : riemannianClosedBallOf g o R => f x) p
      (riemannianBallProbability g hg o R hR : Measure _) := by
  have hK : MeasurableSet (riemannianClosedBallOf g o R) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  apply (MeasurableEmbedding.subtype_coe hK).memLp_map_measure_iff.mp
  rw [map_subtype_riemannianBallProbability]
  exact (hf.restrict (riemannianBallOf g o R)).smul_measure
    (ENNReal.inv_ne_top.mpr (riemannianBall_volume_ne_zero_ne_top g hg o hR).1)
end DifferentialGeometry
