/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindowRadius.Propagation
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.AnnularCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse

/-! Fixed dilations have the same dimensionless harmonic-chart radius on a middle annulus. -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- The chart constant is chosen before the dilation. For each fixed positive scale
up to one the same comparison radius times that scale works on the original annulus. -/
theorem exists_uniform_charts_on_rescaled_fixed_windows {v : ℝ} (hv : 0 < v) :
    ∃ r > (0:ℝ), ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) (δ : ℕ → ℝ),
      (∀ i, 0 ≤ δ i) → (∀ i, δ i ≤ 1) → Tendsto δ atTop (𝓝 0) →
      (∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3*δ i) →
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
        (riemannianBallOf (g i) (p i) 1)) →
      Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
        logVolumeRatio (g i) (δ i) (p i) (1/4)) atTop (𝓝 0) →
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ i in atTop, ∀ x : M i,
        s/2 ≤ (riemannianEDistOf (g i) x (p i)).toReal →
        (riemannianEDistOf (g i) x (p i)).toReal ≤ 3*s →
        HasEllipticChart (g i) (1/2) 2 x (s*r) := by
  let v' := Real.exp (-6) / 4^4 * v
  have hv' : 0 < v' := by dsimp [v']; positivity
  obtain ⟨r,hr,H⟩ := exists_uniform_annular_chart_radius_of_fixed_window hv'
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (3:ℝ) < 4)
  refine ⟨r,hr,?_⟩
  intro M _ _ _ _ _ _ _ g hg p δ hδ hδ₁ hδ₀ hRic
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hp s hs hs₁
  let G i := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) (g i)
  have hG i : RiemannianMetricComplete (G i) := (hg i).scaleMetric _ _
  have hm i : RicciBoundedBelow (g i) (-3*δ i) := by
    simpa [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le (g i) _ (hRic i)
  have hcur i z : Real.sqrt (normSq0S (G i) z 2 (metricRicciAt (G i) z)) ≤ 3*(s^2*δ i) := by
    dsimp only [G]; rw [metricRicci_norm_scale,inv_pow,inv_inv]
    linarith [mul_le_mul_of_nonneg_left (hRic i z) (sq_nonneg s)]
  have hVG i : ENNReal.ofReal v' ≤ riemannianVolumeMeasure (𝓡 4) (M i) (G i)
      (riemannianBallOf (G i) (p i) 1) := by
    have hl := ricciBoundedBelow_of_metricRicci_norm_le (g i) 3
      (fun z => (hRic i z).trans (by linarith [hδ₁ i]))
    have hx : p i ∈ riemannianBallOf (g i) (p i) 1 := by
      change riemannianEDistOf (g i) (p i) (p i) < _; rw [riemannianEDistOf_self]; norm_num
    have h' := rescaled_volume_ball_lower_of_moving_center (g i) (hg i) (p i) (hvol i)
      (by simpa using hl) hx hs zero_lt_one (by linarith)
    norm_num [v',G,movingCenterVolumeConstant] at h' ⊢
    rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-6) / 256)]
  have hp' := tendsto_logVolumeRatio_sub_of_fixed_window M g hg p hδ hδ₀ hm hp
    (a := s*(1/4)) (b := s*4) (by positivity) (by linarith) (by positivity) (by linarith)
  have hpin : Tendsto (fun i => logVolumeRatio (G i) (s^2*δ i) (p i) 4 -
      logVolumeRatio (G i) (s^2*δ i) (p i) (1/4)) atTop (𝓝 0) := by
    apply hp'.congr fun i => ?_
    rw [show logVolumeRatio (G i) (s^2*δ i) (p i) 4 = _ from
      logVolumeRatio_blowup (g i) (p i) (by simp) hs (hδ i) 4,
      show logVolumeRatio (G i) (s^2*δ i) (p i) (1/4) = _ from
      logVolumeRatio_blowup (g i) (p i) (by simp) hs (hδ i) (1/4)]
  have H' := H M G hG p (fun i => s^2*δ i) (fun i => mul_nonneg (sq_nonneg _) (hδ _))
    (by simpa using hδ₀.const_mul (s^2)) hcur hVG hpin
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (G i).toPseudoMetricSpace
  filter_upwards [H'] with i hi x hx hx'
  have he : dist x (p i) = s⁻¹*(riemannianEDistOf (g i) x (p i)).toReal := by
    change (riemannianEDistOf (G i) x (p i)).toReal = _
    dsimp only [G]
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le)]
  have h := hi x (he ▸ (by rw [← div_eq_inv_mul]; exact (le_div_iff₀ hs).mpr (by linarith)))
    (he ▸ (by rw [← div_eq_inv_mul]; exact (div_le_iff₀ hs).mpr (by linarith)))
  have hc : scaleMetric (s^2) (sq_pos_of_pos hs) (G i) = g i := by
    apply SmoothRiemannianMetric.ext_inner
    intro x u w
    simp only [G,scaleMetric_inner]; field_simp
  simpa only [hc] using h.scaleMetric s hs

end DifferentialGeometry.FourManifold
