/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.NoncollapseRadius
import RicciFlow.Geometry.Comparison.CurvatureScaleBallLower

/-! The observation balls and exterior anchors used by the heat-Poisson
construction follow from the source large-scale noncollapse hypotheses.
No radius bound, local noncollapse, or exterior point is assumed. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.VolumeComparison Integral.Measure
  Geometry.Riemannian.BonnetMyers

/-- A numerical threshold depending only on dimension and basepoint volume.
The two non-saturation terms control the source radius and a distant point. -/
def observationScaleThreshold (n : ℕ) (v : ℝ) : ℝ :=
  min (1 / 400) (min (noncollapseRadiusThreshold n v 5)
    (noncollapseRadiusThreshold n v 200))

/-- The observation-scale threshold is positive for positive noncollapse. -/
theorem observationScaleThreshold_pos (n : ℕ) {v : ℝ} (hv : 0 < v) :
    0 < observationScaleThreshold n v := by
  exact lt_min (by norm_num) (lt_min
    (noncollapseRadiusThreshold_pos n hv (by norm_num))
    (noncollapseRadiusThreshold_pos n hv (by norm_num)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every source ball has bounded radius, and every time in its dyadic time
interval has the required curvature buffer, observation-ball inclusion and
actual exterior point. -/
theorem observationScale_geometry
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v r : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hr : 0 < r)
    (hsmall : δ ≤ observationScaleThreshold (Module.finrank ℝ E) v)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p : M) (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {x : M} (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g p 5) :
    r ≤ 10 ∧ ∀ s ∈ Icc (r ^ 2) (2 * r ^ 2),
      δ * (12 * Real.sqrt s) ≤ 1 ∧
      riemannianBallOf g x (12 * Real.sqrt s) ⊆ riemannianBallOf g p δ⁻¹ ∧
      ∃ y : M, 8 * Real.sqrt s ≤ (riemannianEDistOf g x y).toReal := by
  have hδ400 : δ ≤ 1 / 400 := hsmall.trans (min_le_left _ _)
  have hδ5 : δ ≤ noncollapseRadiusThreshold (Module.finrank ℝ E) v 5 :=
    hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ200 : δ ≤ noncollapseRadiusThreshold (Module.finrank ℝ E) v 200 :=
    hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr10 : r ≤ 10 := by
    simpa only [show (2 : ℝ) * 5 = 10 by norm_num] using
      radius_le_two_mul_of_curvature_scale_noncollapse g hg hδ hv (by norm_num)
        hδ5 hRic p hvol hsub
  have hinv : 400 ≤ δ⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hproper := ball_ne_univ_of_curvature_scale_noncollapse g hg hδ hv
    (by norm_num : (0 : ℝ) < 200) hδ200 hRic p hvol
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hball (y : M) (a : ℝ) : riemannianBallOf g y a = _root_.Metric.ball y a := by
    ext z
    change edist y z < ENNReal.ofReal a ↔ dist z y < a
    rw [edist_lt_ofReal, dist_comm]
  have hxp : dist x p < 5 := by
    simp_rw [hball] at hsub
    exact hsub (_root_.Metric.mem_ball_self hr)
  obtain ⟨y, hy⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hproper
  rw [hball, _root_.Metric.mem_ball, not_lt] at hy
  have hxy : 195 ≤ dist x y := by
    have := dist_triangle y x p
    rw [dist_comm y x] at this
    linarith
  refine ⟨hr10, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := (sq_nonneg r).trans hs.1
  have hsqrt : Real.sqrt s ≤ 15 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith only [hs.2, hr10, hr, sq_nonneg (r - 10)]
  refine ⟨?_, ?_, y, ?_⟩
  · nlinarith only [hδ400, hδ, hsqrt,
      mul_le_mul_of_nonneg_left hsqrt hδ.le]
  · intro z hz
    rw [hball, _root_.Metric.mem_ball] at hz ⊢
    have := dist_triangle z x p
    linarith
  · change 8 * Real.sqrt s ≤ (edist x y).toReal
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    linarith

/-- Dimension and basepoint-volume coefficient for observation balls. -/
def observationVolumeCoefficient (n : ℕ) (v : ℝ) : ℝ :=
  v * euclideanUnitBallVolume n / modelVolume (-1) n 2

/-- The observation-volume coefficient is positive in positive dimension. -/
theorem observationVolumeCoefficient_pos {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 < v) :
    0 < observationVolumeCoefficient n v := by
  exact div_pos (mul_pos hv (euclideanUnitBallVolume_pos n))
    (modelVolume_pos hn (by norm_num) ⟨by norm_num, by norm_num⟩)

/-- The actual observation-ball volume lower bound needed by heat-time
selection is derived from the same basepoint noncollapse hypothesis. -/
theorem observationScale_volume_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ v r : ℝ} (hδ : 0 < δ) (hv : 0 < v) (hr : 0 < r)
    (hsmall : δ ≤ observationScaleThreshold (Module.finrank ℝ E) v)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (p : M) (hvol : v * (δ⁻¹) ^ Module.finrank ℝ E ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g p δ⁻¹))
    {x : M} (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g p 5) :
    ∀ s ∈ Icc (r ^ 2) (2 * r ^ 2),
      observationVolumeCoefficient (Module.finrank ℝ E) v *
        s ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (12 * Real.sqrt s)) := by
  intro s hs
  have hs0 : 0 < s := (sq_pos_of_pos hr).trans_le hs.1
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hscale := (observationScale_geometry g hg hδ hv hr hsmall hRic p hvol hsub).2 s hs |>.1
  have hinv : 400 ≤ δ⁻¹ := by
    have hδ400 := hsmall.trans (min_le_left _ _)
    change δ ≤ 1 / 400 at hδ400
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hx : x ∈ riemannianBallOf g p 5 := by
    apply hsub
    change riemannianEDistOf g x x < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hd : riemannianEDistOf g x p ≤ ENNReal.ofReal δ⁻¹ := by
    rw [riemannianEDistOf_comm]
    exact (show riemannianEDistOf g p x < ENNReal.ofReal 5 from hx).le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hR : Real.sqrt s ≤ 2 * δ⁻¹ := by
    have hh : Real.sqrt s ≤ δ⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hδ).mpr
      nlinarith only [hscale, mul_nonneg hδ.le hsqrt.le]
    exact hh.trans (by linarith)
  have hb := ball_volume_lower_of_curvature_scale_noncollapse g hg hδ hv.le hRic p x
    hd hvol hsqrt hR
  have hsub' : riemannianBallOf g x (Real.sqrt s) ⊆
      riemannianBallOf g x (12 * Real.sqrt s) :=
    riemannianBallOf_mono g x (by linarith)
  have hm := ENNReal.toReal_mono
    (riemannianBall_volume_ne_zero_ne_top g hg x (by positivity : 0 < 12 * Real.sqrt s)).2
    (measure_mono hsub')
  have hp : Real.sqrt s ^ Module.finrank ℝ E = s ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    congr 1
    ring
  rw [hp] at hb
  exact hb.trans hm

end CheegerJiangNaber
