/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.BallIntersection
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio

/-! Local Ricci comparison for intersections with the original conditioning ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]


open Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers
open scoped ProbabilityTheory
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci comparison controls volumes intersected with the reference ball. -/
theorem riemannianBall_inter_volume_le_hyperbolic_ratio
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {q R a b : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (ha : 0 < a) (hab : a ≤ b) (hbR : b ≤ R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o R) :
    riemannianVolumeMeasure I M g
        (riemannianBallOf g o R ∩ riemannianBallOf g x b) ≤
      ENNReal.ofReal
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (2 * b) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (a / 4)) *
        riemannianVolumeMeasure I M g
          (riemannianBallOf g o R ∩ riemannianBallOf g x a) := by
  let μ := riemannianVolumeMeasure I M g
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨y, hy⟩ := exists_riemannianBall_subset_inter_of_mem_closedBall g hg o hR ha hx
  rw [min_eq_left (hab.trans hbR)] at hy
  have hyself : y ∈ riemannianBallOf g y (a / 4) := by
    change riemannianEDistOf g y y < ENNReal.ofReal (a / 4)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hyA : riemannianEDistOf g o y < ENNReal.ofReal R := (hy hyself).1
  have hyx : riemannianEDistOf g y x < ENNReal.ofReal a := by
    rw [riemannianEDistOf_comm]
    exact (hy hyself).2
  have hsub : riemannianBallOf g x b ⊆ riemannianBallOf g y (2 * b) := by
    intro z hz
    change riemannianEDistOf g y z < ENNReal.ofReal (2 * b)
    calc
      riemannianEDistOf g y z ≤ riemannianEDistOf g y x + riemannianEDistOf g x z :=
        riemannianEDistOf_triangle g y x z
      _ < ENNReal.ofReal b + ENNReal.ofReal b :=
        ENNReal.add_lt_add (hyx.trans_le (ENNReal.ofReal_le_ofReal hab)) hz
      _ = ENNReal.ofReal (2 * b) := by
        rw [← ENNReal.ofReal_add hb.le hb.le]
        congr 1
        ring
  have houter : riemannianBallOf g y (2 * b) ⊆ riemannianBallOf g o (3 * R) := by
    intro z hz
    change riemannianEDistOf g o z < ENNReal.ofReal (3 * R)
    calc
      riemannianEDistOf g o z ≤ riemannianEDistOf g o y + riemannianEDistOf g y z :=
        riemannianEDistOf_triangle g o y z
      _ < ENNReal.ofReal R + ENNReal.ofReal (2 * R) :=
        ENNReal.add_lt_add hyA (hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
      _ = ENNReal.ofReal (3 * R) := by
        rw [← ENNReal.ofReal_add hR.le (by positivity)]
        congr 1
        ring
  exact (measure_mono (inter_subset_right.trans hsub)).trans
    ((riemannianBallOf_volume_le_hyperbolic_ratio g hg y hq (by positivity)
      (by linarith) (ricciBoundedBelowOn_mono houter hRic)).trans
      (mul_le_mul' le_rfl (measure_mono hy)))

end DifferentialGeometry
