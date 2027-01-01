/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.SmallVolumes
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension

/-! Moving a good volume scale to a nearby center in the original manifold. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bishop comparison bounds the change of normalized log volume by the change of model
volume across the displacement of the center. -/
theorem abs_logVolumeRatio_sub_le_model_growth (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) {k r d : ℝ} (hk : 0 ≤ k) (hr : 0 < r) (hd : 0 ≤ d)
    (hR : RicciBoundedBelow g (-3 * k)) {x y : M} (hxy : (riemannianEDistOf g x y).toReal ≤ d) :
    |logVolumeRatio g k x r - logVolumeRatio g k y r| ≤
      Real.log (modelVolume (-k) 4 (r+d) / modelVolume (-k) 4 r) := by
  let μ := riemannianVolumeMeasure (𝓡 4) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hl : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ)*(-k)) := by
    simpa [mul_neg] using hR
  have hr' := add_pos_of_pos_of_nonneg hr hd
  have hmodel {s : ℝ} (hs : 0 < s) : 0 < modelVolume (-k) 4 s := modelVolume_pos (by decide) hs
    ⟨hs.le,fun h => (not_lt_of_ge (neg_nonpos.mpr hk) h).elim⟩
  have H (x y : M) (hxy : (riemannianEDistOf g x y).toReal ≤ d) :
      logVolumeRatio g k x r - logVolumeRatio g k y r ≤
      Real.log (modelVolume (-k) 4 (r+d) / modelVolume (-k) 4 r) := by
    have hsub : riemannianBallOf g y r ⊆ riemannianBallOf g x (r+d) := by
      intro z hz
      have hh := (riemannianEDistOf_triangle g x y z).trans_lt (ENNReal.add_lt_add_of_le_of_lt
        (riemannianEDistOf_ne_top g x y)
        ((ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g x y) hd).mpr hxy) hz)
      rwa [← ENNReal.ofReal_add hd hr.le, add_comm d r] at hh
    have hfin : μ (riemannianBallOf g x (r+d)) ≠ ⊤ := ((measure_mono
      (show riemannianBallOf g x (r+d) ⊆ riemannianClosedBallOf g x (r+d) from
        fun _ h => (show _ < ENNReal.ofReal _ from h).le)).trans_lt
      (hg.closedEBall_isCompact x (r+d)).measure_lt_top).ne
    have hlog := Real.log_le_log (riemannianBall_volume_real_pos g hg y hr)
      (measureReal_mono (μ := μ) hsub hfin)
    have hb := logVolumeRatio_monotoneOn g hg hk hl x hr hr' (show r ≤ r+d by linarith)
    have hex (z : M) (s : ℝ) (hs : 0 < s) : logVolumeRatio g k z s =
        Real.log (modelVolume (-k) 4 s) - Real.log (μ.real (riemannianBallOf g z s)) := by
      rw [logVolumeRatio,finrank_euclideanSpace_fin,Real.log_div
        (riemannianBall_volume_real_pos g hg z hs).ne' (hmodel hs).ne']; ring
    rw [hex x _ hr,hex x _ hr'] at hb
    rw [hex x _ hr,hex y _ hr,Real.log_div (hmodel hr').ne' (hmodel hr).ne']
    linarith
  exact abs_sub_le_iff.mpr ⟨H x y hxy, H y x (by rwa [riemannianEDistOf_comm])⟩

/-- Moving by at most δs/256 changes each comparison on the four-scale window by at most
δ / 8, uniformly at all sufficiently small original scales s. -/
theorem abs_logVolumeRatio_sub_le_of_nearby_center (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) {k δ s r : ℝ} (hk : 0 ≤ k) (hk₁ : k ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s) (hsδ : s ≤ δ / 1024)
    (hr : s / 4 ≤ r) (hr' : r ≤ 4 * s) (hR : RicciBoundedBelow g (-3 * k)) {x y : M}
    (hxy : (riemannianEDistOf g x y).toReal ≤ (δ / 256) * s) :
    |logVolumeRatio g k x r - logVolumeRatio g k y r| ≤ δ / 8 := by
  let d := δ / 256*s
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hr₀ : 0 < r := (div_pos hs (by norm_num)).trans_le hr
  apply (abs_logVolumeRatio_sub_le_model_growth g hg hk hr₀ hd hR hxy).trans
  let q := Real.sqrt k
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq₁ : q ≤ 1 := (Real.sqrt_le_one).mpr hk₁
  have hR' : r ≤ r+d := by linarith
  have hgrowth := hyperbolicRadialVolume_ratio_le_power 3 hq hr₀ hR'
  have hm (a : ℝ) : modelVolume (-k) 4 a =
      4 * euclideanUnitBallVolume 4 * hyperbolicRadialVolume q 3 a := by
    rw [modelVolume_eq_hypRadVol_of_nonpos _ _ _ (neg_nonpos.mpr hk)]
    norm_num [q]
  rw [hm,hm,mul_div_mul_left _ _ (mul_pos (by norm_num) (euclideanUnitBallVolume_pos 4)).ne']
  have hp := div_pos (hyperbolicRadialVolume_pos (d := 3) hq (hr₀.trans_le hR'))
    (hyperbolicRadialVolume_pos hq (d := 3) hr₀)
  apply (Real.log_le_log hp hgrowth).trans
  have H : 0 < (r+d)/r := div_pos (hr₀.trans_le hR') hr₀
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos H _).ne',Real.log_exp,Real.log_pow]
  have hd₁ : d ≤ s := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_right hδ₁ hs.le]
  have hqR := mul_le_mul_of_nonneg_right hq₁ (show 0 ≤ 3*(r+d) by positivity)
  have hratio : (r+d)/r ≤ 1+δ/64 := (div_le_iff₀ hr₀).mpr (by
    dsimp [d]; nlinarith [mul_le_mul_of_nonneg_left hr hδ.le])
  have hlog := Real.log_le_sub_one_of_pos H
  norm_num at *
  nlinarith

end DifferentialGeometry.FourManifold
