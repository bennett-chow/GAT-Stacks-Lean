/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.HyperbolicBoundaryLayer
import CheegerColdingNaber.Geometry.Comparison.LocalVolumeRatio
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Uniform small boundary layers in actual Ricci-bounded unit balls.
Source: Chow, Lectures on Differential Geometry, GSM245, chow-lecture11.tex,
`Bishop-Gromov relative volume comparison theo`, `eq: r1r2 to be equality Bishop`.
The local Ricci version uses the already proved polar-coordinate comparison. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual unit-ball boundary layer has at most a dimension-only linear
fraction of the ball's volume. No noncollapsing assumption or convergence
of the spaces is needed. -/
theorem riemannian_unit_boundary_layer_volume_le
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 1)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    (riemannianVolumeMeasure I M g).real
      (riemannianBallOf g o 1 \ riemannianBallOf g o a) ≤
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) *
        Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (1 - a) *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o 1) := by
  let μ := riemannianVolumeMeasure I M g
  let d := Module.finrank ℝ E - 1
  let A := hyperbolicRadialVolume 1 d a
  let B := hyperbolicRadialVolume 1 d 1
  have hA : 0 < A := hyperbolicRadialVolume_pos (by norm_num) ha
  have hB : 0 < B := hyperbolicRadialVolume_pos (by norm_num) (by norm_num)
  have hfa := riemannianBall_volume_ne_zero_ne_top g hg o ha
  have hf1 := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1)
  have hcomp := riemannianBallOf_volume_le_hyperbolic_ratio g hg o
    (q := 1) (by norm_num) ha ha1 (by simpa only [one_pow, neg_mul, mul_one, mul_neg] using hRic)
  have hcomp' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfa.2) hcomp
  have hratio : μ.real (riemannianBallOf g o 1) ≤
      (B / A) * μ.real (riemannianBallOf g o a) := by
    change μ.real (riemannianBallOf g o 1) ≤
      (ENNReal.ofReal (B / A) * μ (riemannianBallOf g o a)).toReal at hcomp'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hB.le hA.le)] at hcomp'
    exact hcomp'
  have hinner : A / B * μ.real (riemannianBallOf g o 1) ≤
      μ.real (riemannianBallOf g o a) := by
    have hh := mul_le_mul_of_nonneg_left hratio (div_nonneg hA.le hB.le)
    have he : A / B * ((B / A) * μ.real (riemannianBallOf g o a)) =
        μ.real (riemannianBallOf g o a) := by field_simp
    exact hh.trans_eq he
  have hset := riemannianBallOf_mono g o ha1
  have hmeas : MeasurableSet (riemannianBallOf g o a) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  rw [measureReal_sdiff hset hmeas hf1.2]
  have hmodel := hyperbolic_unit_boundary_layer_le d ha.le ha1
  have hbound := mul_le_mul_of_nonneg_right hmodel
    (measureReal_nonneg (μ := μ) (s := riemannianBallOf g o 1))
  change (1 - A / B) * μ.real (riemannianBallOf g o 1) ≤ _ at hbound
  change μ.real (riemannianBallOf g o 1) - μ.real (riemannianBallOf g o a) ≤
    ((d : ℝ) + 1) * Real.exp d * (1 - a) * μ.real (riemannianBallOf g o 1)
  nlinarith only [hinner, hbound]
end DifferentialGeometry
