/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage

/-! Explicit volume losses for moving averaging balls under a scaled lower
Ricci bound. No noncollapse or assumed volume-ratio estimate is needed. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Scaled lower Ricci curvature gives the explicit exponential-times-power
volume comparison at arbitrary positive radii. -/
theorem ball_volume_le_scaledRicci_power (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    riemannianVolumeMeasure I M g (riemannianBallOf g x R) ≤
      ENNReal.ofReal (Real.exp (δ * ((Module.finrank ℝ E : ℝ) - 1) * R) *
        (R / r) ^ Module.finrank ℝ E) *
      riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g x R)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(δ ^ 2))) := by
    intro y _ v
    simpa only [Nat.cast_sub hn, Nat.cast_one, mul_neg, neg_mul] using hRic y v
  have hratio := hyperbolicRadialVolume_ratio_le_power (Module.finrank ℝ E - 1) hδ hr hrR
  rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one] at hratio
  exact (riemannianBallOf_volume_le_hyperbolic_ratio g hg x hδ hr hrR hRic').trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hratio) le_rfl)

/-- Recentring the larger ball incurs an explicit, proved relative-volume loss. -/
theorem moving_ball_volume_le_scaledRicci_power (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (x z : M) {d r R : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (hR : 0 ≤ R)
    (hdist : riemannianEDistOf g x z ≤ ENNReal.ofReal d) (hrR : r ≤ d + R) :
    riemannianVolumeMeasure I M g (riemannianBallOf g z R) ≤
      ENNReal.ofReal (Real.exp (δ * ((Module.finrank ℝ E : ℝ) - 1) * (d + R)) *
        ((d + R) / r) ^ Module.finrank ℝ E) *
      riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  have hsub : riemannianBallOf g z R ⊆ riemannianBallOf g x (d + R) := by
    intro y hy
    change riemannianEDistOf g x y < ENNReal.ofReal (d + R)
    have ht := (riemannianEDistOf_triangle g x z y).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist) hdist hy)
    simpa only [ENNReal.ofReal_add hd hR] using ht
  exact (measure_mono hsub).trans
    (ball_volume_le_scaledRicci_power g hg hδ hRic x hr hrR)

/-- Transfer a nonnegative normalized average to a nested ball with another
center. Positive finite masses and the relative-volume factor are derived. -/
theorem moving_ball_average_le_scaledRicci_power (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (x z : M) {d r R : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    (hdist : riemannianEDistOf g x z ≤ ENNReal.ofReal d) (hnest : d + r ≤ R)
    (F : M → ℝ≥0∞) :
    (∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r]) ≤
      ENNReal.ofReal (Real.exp (δ * ((Module.finrank ℝ E : ℝ) - 1) * (d + R)) *
        ((d + R) / r) ^ Module.finrank ℝ E) *
      (∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z R]) := by
  have hR : 0 < R := by linarith
  have hzx : riemannianEDistOf g z x ≤ ENNReal.ofReal d := by
    simpa only [riemannianEDistOf_comm] using hdist
  have hsub : riemannianBallOf g x r ⊆ riemannianBallOf g z R := by
    intro y hy
    have ht := (riemannianEDistOf_triangle g z x y).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzx) hzx hy)
    have ht' : riemannianEDistOf g z y < ENNReal.ofReal (d + r) := by
      simpa only [ENNReal.ofReal_add hd hr.le] using ht
    exact ht'.trans_le (ENNReal.ofReal_le_ofReal hnest)
  have hm := riemannianBall_volume_ne_zero_ne_top g hg x hr
  have hM := (riemannianBall_volume_ne_zero_ne_top g hg z hR).2
  exact ProbabilityTheory.lintegral_cond_le_of_mass_le hsub hm.1 hm.2 hM
    (moving_ball_volume_le_scaledRicci_power g hg hδ hRic x z hd hr hR.le hdist
      (by linarith)) F le_rfl

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
