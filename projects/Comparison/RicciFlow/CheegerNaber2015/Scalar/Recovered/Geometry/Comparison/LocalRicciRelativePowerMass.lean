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

/-- Every small ball centered in the closed half-ball has a dimensional power
lower mass relative to the original half-ball, using Ricci control only on B2.
The estimate permits collapse and contains no absolute volume lower bound. -/
theorem riemannianBall_relative_power_mass
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 0 < Module.finrank ℝ E) (o : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {x : M} (hx : x ∈ riemannianClosedBallOf g o (1 / 2)) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2)) ≤
      (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r ^ Module.finrank ℝ E) *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let D := Real.exp ((n - 1 : ℕ) : ℝ) / r ^ n
  have hD : 0 ≤ D := by positivity
  have hball (z y : M) (s : ℝ) : y ∈ riemannianBallOf g z s ↔ dist z y < s := by
    change edist z y < ENNReal.ofReal s ↔ _
    rw [edist_lt_ofReal]
  have hx' : dist o x ≤ 1 / 2 := by
    change edist o x ≤ ENNReal.ofReal (1 / (2 : ℝ)) at hx
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
  have hsub : riemannianBallOf g o (1 / 2) ⊆ riemannianBallOf g x 1 := by
    intro y hy
    apply (hball x y 1).mpr
    have hh := dist_triangle x o y
    have hy' := (hball o y (1 / 2)).mp hy
    rw [dist_comm x o] at hh
    linarith
  have houter : riemannianBallOf g x 1 ⊆ riemannianBallOf g o 2 := by
    intro y hy
    apply (hball o y 2).mpr
    have hh := dist_triangle o x y
    have hy' := (hball x y 1).mp hy
    linarith
  have hRicx : ricciBoundedBelowOn g (riemannianBallOf g x 1)
      (((n - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
    intro y hy v
    simpa only [one_pow, mul_neg, mul_one] using! hRic y (houter hy) v
  have hratio : hyperbolicRadialVolume 1 (n - 1) 1 /
      hyperbolicRadialVolume 1 (n - 1) r ≤ D := by
    have hh := hyperbolicRadialVolume_ratio_le_power (n - 1)
      (by norm_num : (0 : ℝ) ≤ 1) hr hr1
    have hn' : n - 1 + 1 = n := by dsimp only [n]; omega
    simpa only [one_mul, mul_one, hn', div_pow, one_pow, D, div_eq_mul_inv, inv_pow] using hh
  have hm : μ (riemannianBallOf g o (1 / 2)) ≤
      ENNReal.ofReal D * μ (riemannianBallOf g x r) :=
    (measure_mono hsub).trans
      ((riemannianBallOf_volume_le_hyperbolic_ratio g hg x (by norm_num : (0 : ℝ) ≤ 1)
        hr hr1 hRicx).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) le_rfl))
  have hfin := (riemannianBall_volume_ne_zero_ne_top g hg x hr).2
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hm
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] using! hreal
end DifferentialGeometry
