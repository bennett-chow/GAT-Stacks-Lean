/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciNearbyMeans
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciBallAverageL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciPowerVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.NestedMean
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Uniform small-scale Poincare and comparisons of actual nested ball means. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Riemannian.VolumeComparison Integral.Measure
  Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Consecutive-scale nearby ball means have an actual pointwise difference
bound in terms of the original gradient L2 mass. The function is smooth only
on B2, and no mean-value or Sobolev input is used. -/
theorem abs_nearby_ball_means_le_gradient_L2
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o z w : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 30)
    (hz : z ∈ riemannianClosedBallOf g o (1 / 2))
    (hzw : riemannianEDistOf g z w ≤ ENNReal.ofReal (3 * r))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g o 2)) :
    |(∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)]) -
      ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g w r]| ≤
      10 * (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 8 ^ Module.finrank ℝ E) *
        localRicciPoincareBound (Module.finrank ℝ E) * r *
          Real.sqrt ((Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) /
            (15 * r) ^ Module.finrank ℝ E) *
            (∫ y in riemannianBallOf g o 1, normGradSqFun g f y
              ∂riemannianVolumeMeasure I M g) /
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let D := Real.exp ((n - 1 : ℕ) : ℝ) * 8 ^ n
  let V := μ.real (riemannianBallOf g o (1 / 2))
  let F := ∫ y in riemannianBallOf g o 1, normGradSqFun g f y ∂μ
  let B := (Real.exp ((n - 1 : ℕ) : ℝ) / (15 * r) ^ n) * F / V
  let Q := ∫ y, Real.sqrt (normGradSqFun g f y) ∂μ[|riemannianBallOf g z (15 * r)]
  have hsub : riemannianBallOf g z 1 ⊆ riemannianBallOf g o 2 := by
    intro y hy
    change edist o y < ENNReal.ofReal 2
    rw [edist_lt_ofReal]
    have hz' : dist o z ≤ 1 / 2 := by
      change edist o z ≤ ENNReal.ofReal (1 / (2 : ℝ)) at hz
      rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hz
    change edist z y < ENNReal.ofReal 1 at hy
    rw [edist_lt_ofReal] at hy
    have hh := dist_triangle o z y
    linarith
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g z 1)
      (-((n - 1 : ℕ) : ℝ)) := fun y hy v => hRic y (hsub hy) v
  have hf' : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g z 1) :=
    (hf.of_le (by simp)).mono hsub
  have hp := abs_nearby_ball_means_le_uniform_gradient g hg hn z w hr hr1 hzw hRic' hf'
  have hec : ContinuousOn (fun y => Real.sqrt (normGradSqFun g f y))
      (riemannianBallOf g o 2) :=
    (contMDiffOn_inner_gradFun g
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const) hf hf).continuousOn.sqrt
  have hQ := sq_ball_average_abs_le_local_L2 g hg (by omega) o
    (by positivity : 0 < 15 * r) (by linarith) hRic hz hec
  simp only [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (normGradSqFun_nonneg g f _)] at hQ
  have hB0 : 0 ≤ B := (sq_nonneg Q).trans hQ
  have hQs : Q ≤ Real.sqrt B := by
    have hh := Real.sq_sqrt hB0
    have hs := Real.sqrt_nonneg B
    change Q ^ 2 ≤ B at hQ
    nlinarith only [hh, hs, hQ]
  have hC0 : 0 ≤ 2 * D * localRicciPoincareBound n * (5 * r) := by
    have hh := local_ricci_poincare_bound_pos n
    dsimp only [D]
    positivity
  have hh := hp.trans (mul_le_mul_of_nonneg_left hQs hC0)
  convert hh using 1
  ring
end DifferentialGeometry
