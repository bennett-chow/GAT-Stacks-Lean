/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Comparison.LocalRicciPoincareUniform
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

/-- Nearby ball means at consecutive scales differ by a dimension-only
multiple of radius times an actual enlarged-ball gradient average. Only one
unit Ricci and regularity buffer around the first center is required. -/
theorem abs_nearby_ball_means_le_uniform_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (z w : M) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 30)
    (hzw : riemannianEDistOf g z w ≤ ENNReal.ofReal (3 * r))
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g z 1)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g z 1)) :
    |(∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (2 * r)]) -
      ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g w r]| ≤
      2 * (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 8 ^ Module.finrank ℝ E) *
        localRicciPoincareBound (Module.finrank ℝ E) * (5 * r) *
          ∫ y, Real.sqrt (normGradSqFun g f y)
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z (15 * r)] := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let n := Module.finrank ℝ E
  let D := Real.exp ((n - 1 : ℕ) : ℝ) * 8 ^ n
  have hD : 0 ≤ D := by positivity
  have hdzw : dist z w ≤ 3 * r := by
    change edist z w ≤ ENNReal.ofReal (3 * r) at hzw
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hzw
  have hball (x y : M) (t : ℝ) : y ∈ riemannianBallOf g x t ↔ dist x y < t := by
    change edist x y < ENNReal.ofReal t ↔ _
    rw [edist_lt_ofReal]
  have hCW : riemannianBallOf g w r ⊆ riemannianBallOf g z (5 * r) := by
    intro y hy
    apply (hball z y (5 * r)).mpr
    have hh := dist_triangle z w y
    have hy' := (hball w y r).mp hy
    linarith
  have hBW : riemannianBallOf g z (5 * r) ⊆ riemannianBallOf g w (8 * r) := by
    intro y hy
    apply (hball w y (8 * r)).mpr
    have hh := dist_triangle w z y
    rw [dist_comm w z] at hh
    have hy' := (hball z y (5 * r)).mp hy
    linarith
  have hW1 : riemannianBallOf g w (8 * r) ⊆ riemannianBallOf g z 1 := by
    intro y hy
    apply (hball z y 1).mpr
    have hh := dist_triangle z w y
    have hy' := (hball w y (8 * r)).mp hy
    linarith
  have hRicz : ricciBoundedBelowOn g (riemannianBallOf g z (5 * r))
      (-((n - 1 : ℕ) : ℝ)) := by
    intro y hy v
    exact hRic y (riemannianBallOf_mono g z (by linarith : 5 * r ≤ 1) hy) v
  have hRicw : ricciBoundedBelowOn g (riemannianBallOf g w (8 * r))
      (-((n - 1 : ℕ) : ℝ)) := fun y hy v => hRic y (hW1 hy) v
  have hmassA : μ (riemannianBallOf g z (5 * r)) ≤
      ENNReal.ofReal D * μ (riemannianBallOf g z (2 * r)) := by
    have hh := riemannianBall_volume_le_dimension_power g hg (by omega) z
      (by positivity : 0 < 2 * r) (by linarith : 2 * r ≤ 5 * r) (by linarith) hRicz
    rw [show (5 * r) / (2 * r) = (5 / 2 : ℝ) by field_simp] at hh
    apply hh.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) (by norm_num : (5 / 2 : ℝ) ≤ 8) n)
      (Real.exp_pos _).le
  have hmassC : μ (riemannianBallOf g z (5 * r)) ≤
      ENNReal.ofReal D * μ (riemannianBallOf g w r) := by
    have hh := riemannianBall_volume_le_dimension_power g hg (by omega) w
      hr (by linarith : r ≤ 8 * r) (by linarith) hRicw
    rw [show (8 * r) / r = (8 : ℝ) by field_simp] at hh
    exact (measure_mono hBW).trans hh
  have hK1 : riemannianClosedBallOf g z (5 * r) ⊆ riemannianBallOf g z 1 := by
    intro y hy
    exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by norm_num : (0 : ℝ) < 1)).mpr (by linarith))
  have hfi : IntegrableOn f (riemannianBallOf g z (5 * r)) μ :=
    ((hf.continuousOn.mono hK1).integrableOn_compact
      (hg.closedEBall_isCompact z (5 * r))).mono_set
      (fun y hy => (show riemannianEDistOf g z y < ENNReal.ofReal (5 * r) from hy).le)
  have hmA := riemannianBall_volume_ne_zero_ne_top g hg z (by positivity : 0 < 2 * r)
  have hmB := riemannianBall_volume_ne_zero_ne_top g hg z (by positivity : 0 < 5 * r)
  have hmC := riemannianBall_volume_ne_zero_ne_top g hg w hr
  have hA := ProbabilityTheory.abs_integral_cond_sub_le_mean_oscillation
    (riemannianBallOf_mono g z (by linarith : 2 * r ≤ 5 * r))
    hmA.1 hmA.2 hmB.2 hD hmassA hfi
  have hC := ProbabilityTheory.abs_integral_cond_sub_le_mean_oscillation
    hCW hmC.1 hmC.2 hmB.2 hD hmassC hfi
  have hP := integral_cond_abs_sub_ball_average_le_uniform_gradient g hg hn z
    (by positivity : 0 < 5 * r) (by linarith) hRic hf
  rw [show (3 : ℝ) * (5 * r) = 15 * r by ring] at hP
  have hbound := (abs_sub_le (∫ y, f y ∂μ[|riemannianBallOf g z (2 * r)])
    (∫ y, f y ∂μ[|riemannianBallOf g z (5 * r)])
    (∫ y, f y ∂μ[|riemannianBallOf g w r])).trans
      (add_le_add hA (by simpa only [abs_sub_comm] using hC))
  have hP' := mul_le_mul_of_nonneg_left hP hD
  dsimp only [D] at hP'
  nlinarith only [hbound, hP']
end DifferentialGeometry
