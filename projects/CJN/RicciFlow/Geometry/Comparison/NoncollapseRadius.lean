/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.VolumeRatioUnitLower
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.Geometry.Metric.RiemannianBallRadius

/-! Large-scale noncollapse prevents a fixed ball from filling the manifold. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

/-- A sufficient inverse-curvature threshold for noncollapse to force a point
outside a radius-R ball. It depends only on dimension, volume lower bound and R. -/
def noncollapseRadiusThreshold (n : ℕ) (v R : ℝ) : ℝ :=
  min (1 / R) (v / (2 * unitModelVolumeUpper n * R))

theorem noncollapseRadiusThreshold_pos (n : ℕ) {v R : ℝ} (hv : 0 < v) (hR : 0 < R) :
    0 < noncollapseRadiusThreshold n v R := by
  have hC := unitModelVolumeUpper_pos n
  unfold noncollapseRadiusThreshold
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Below the curvature scale, the actual ball volume has a dimension-only
Euclidean-power upper bound. -/
theorem ball_volume_le_dimensional_power (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hscale : δ * R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2)) (p : M) :
    (riemannianVolumeMeasure I M g).real (riemannianBallOf g p R) ≤
      unitModelVolumeUpper (Module.finrank ℝ E) * R ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hK : -(δ ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg δ)
  have hRic' : RicciBoundedBelow g (((n - 1 : ℕ) : ℝ) * (-(δ ^ 2))) := by
    simpa only [n, Nat.cast_sub hn, Nat.cast_one, mul_neg, neg_mul] using hRic
  have hm := modelVolume_pos hn hR ⟨hR.le, fun h => (not_lt_of_ge hK h).elim⟩
  have hb := (smoothVolumeRatio_comparison g hg hK hRic' p).2.2 R hR
  have hvol := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hm).ne'
    ENNReal.ofReal_ne_top).mp hb
  rw [one_mul] at hvol
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [ENNReal.toReal_ofReal hm.le] at hreal
  have hmodel := modelVolume_le_euclidean_mul_exp hn hδ le_rfl hK hR.le
  have hexp : δ * ((n - 1 : ℕ) : ℝ) * R ≤ ((n - 1 : ℕ) : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right hscale
      (show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by positivity)]
  calc
    _ ≤ modelVolume (-(δ ^ 2)) n R := hreal
    _ ≤ modelVolume 0 n R * Real.exp (δ * ((n - 1 : ℕ) : ℝ) * R) := hmodel
    _ ≤ modelVolume 0 n R * Real.exp ((n - 1 : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      rw [modelVolume_zero n R hn]
      exact mul_nonneg (euclideanUnitBallVolume_pos n).le (pow_nonneg hR.le n)
    _ = _ := by rw [modelVolume_zero n R hn]; unfold unitModelVolumeUpper; ring

/-- The actual large-ball noncollapse hypothesis rules out saturation of the
radius-R ball once δ is below the explicit geometric threshold. -/
theorem ball_ne_univ_of_curvature_scale_noncollapse
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v R : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hR : 0 < R)
    (hsmall : δ ≤ noncollapseRadiusThreshold (Module.finrank ℝ E) v R)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p : M) (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹)) :
    riemannianBallOf g p R ≠ univ := by
  let n := Module.finrank ℝ E
  let C := unitModelVolumeUpper n
  have hC : 0 < C := unitModelVolumeUpper_pos n
  have hscale : δ * R ≤ 1 :=
    (le_div_iff₀ hR).mp (hsmall.trans (min_le_left _ _))
  have hsmall' : δ * (2 * C * R) ≤ v :=
    (le_div_iff₀ (by positivity)).mp (hsmall.trans (min_le_right _ _))
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hpower : (δ * R) ^ n ≤ δ * R := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk, pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hscale)
  have hgap : C * R ^ n < v * (δ⁻¹) ^ n := by
    have hp : 0 < δ ^ n := pow_pos hδ n
    apply (mul_lt_mul_iff_right₀ hp).mp
    have hcancel : δ ^ n * (v * (δ⁻¹) ^ n) = v := by
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, mul_one]
    rw [hcancel]
    have hbound : δ ^ n * (C * R ^ n) ≤ v / 2 := by
      calc
        _ = C * (δ * R) ^ n := by rw [mul_pow]; ring
        _ ≤ C * (δ * R) := mul_le_mul_of_nonneg_left hpower hC.le
        _ ≤ v / 2 := by nlinarith only [hsmall']
    exact hbound.trans_lt (by linarith)
  intro hfull
  have hsub : riemannianBallOf g p δ⁻¹ ⊆ riemannianBallOf g p R := by
    rw [hfull]
    exact subset_univ _
  have hmono := ENNReal.toReal_mono
    (riemannianBall_volume_ne_zero_ne_top g hg p hR).2 (measure_mono hsub)
  have hupper := ball_volume_le_dimensional_power g hg hδ.le hR hscale hRic p
  exact (not_lt_of_ge (hvol.trans (hmono.trans hupper))) hgap

/-- Large-scale noncollapse supplies the missing non-saturation hypothesis
for the radius bound of every ball contained in the fixed radius-R ball. -/
theorem radius_le_two_mul_of_curvature_scale_noncollapse
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v R : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hR : 0 < R)
    (hsmall : δ ≤ noncollapseRadiusThreshold (Module.finrank ℝ E) v R)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p : M) (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {x : M} {r : ℝ} (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g p R) :
    r ≤ 2 * R :=
  radius_le_two_mul_of_riemannianBall_subset g hR.le
    (ball_ne_univ_of_curvature_scale_noncollapse g hg hδ hv hR hsmall hRic p hvol) hsub

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
