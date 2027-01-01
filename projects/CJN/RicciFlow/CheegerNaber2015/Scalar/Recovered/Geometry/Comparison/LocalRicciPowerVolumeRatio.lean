/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Local relative small-ball masses with an explicit dimensional power. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local Ricci control bounds concentric volume growth by a dimension power
at every outer radius at most one. This uses relative, not absolute, mass. -/
theorem riemannianBall_volume_le_dimension_power
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 0 < Module.finrank ℝ E) (o : M) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hR1 : R ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    riemannianVolumeMeasure I M g (riemannianBallOf g o R) ≤
      ENNReal.ofReal (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
        (R / r) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g o r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hR0 : 0 < R := hr.trans_le hrR
  let n := Module.finrank ℝ E
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o R)
      (((n - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro x hx v
    simpa only [one_pow, mul_neg, mul_one] using hRic x hx v
  have hh := hyperbolicRadialVolume_ratio_le_power (n - 1)
    (by norm_num : (0 : ℝ) ≤ 1) hr hrR
  have hn' : n - 1 + 1 = n := by dsimp only [n]; omega
  rw [hn', one_mul] at hh
  have he : Real.exp (((n - 1 : ℕ) : ℝ) * R) ≤ Real.exp ((n - 1 : ℕ) : ℝ) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hR1)
  have hb := hh.trans (mul_le_mul_of_nonneg_right he (by positivity))
  exact (riemannianBallOf_volume_le_hyperbolic_ratio g hg o
    (by norm_num : (0 : ℝ) ≤ 1) hr hrR hRic').trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hb) le_rfl)
end DifferentialGeometry
