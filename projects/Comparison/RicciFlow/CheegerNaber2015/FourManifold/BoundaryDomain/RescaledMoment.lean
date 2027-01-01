/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.FirstMoment

/-! A first curvature moment bound at every sufficiently small scale and nearby center. -/
noncomputable section
open Set Manifold MeasureTheory Metric
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Curvature Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Integral.Measure Tensor0SBundle
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The first curvature moment on the original moving-center two-ball, measured at its
own scale, is uniformly bounded. The ball requires no volume-ratio pinching. -/
theorem exists_blowup_two_ball_lintegral_curvature_bound {v : ℝ} (hv : 0 < v) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (_hg : RiemannianMetricComplete g) (p : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ 3) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 2, ∀ (s : ℝ) (hs : 0 < s), s ≤ 1/2 →
      let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
      (∫⁻ y in riemannianBallOf G x 2, ENNReal.ofReal (riemannCurvatureNorm G y)
        ∂riemannianVolumeMeasure (𝓡 4) M G) ≤ K := by
  let w := v/(3^4*Real.exp 9)
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨K,hK,HK⟩ := exists_unit_lintegral_curvature_bound hw
  refine ⟨4*K,ENNReal.mul_ne_top (by norm_num) hK,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hR
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hV x hx s hs hsmall
  let c := 2*s
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 := by dsimp [c]; linarith
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let H := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
  let B := riemannianBallOf g x c
  have hB : riemannianBallOf G x 2 = B := by
    have hh := riemannianBallOf_scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g x c
    rwa [Real.sqrt_sq (inv_nonneg.mpr hs.le),show s⁻¹*c = 2 by dsimp [c]; field_simp] at hh
  have hB' : riemannianBallOf H x 1 = B := by
    have hh := riemannianBallOf_scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g x c
    rwa [Real.sqrt_sq (inv_nonneg.mpr hc.le),inv_mul_cancel₀ hc.ne'] at hh
  have hRH (y : M) : Real.sqrt (normSq0S H y 2 (metricRicciAt H y)) ≤ 3 := by
    dsimp only [H]
    rw [metricRicci_norm_scale,inv_pow,inv_inv]
    apply (mul_le_mul_of_nonneg_left (hR y) (sq_nonneg c)).trans
    nlinarith [sq_nonneg (1-c),mul_nonneg (sub_nonneg.mpr hc₁) (by linarith : 0 ≤ 1+c)]
  have hlow := ricciBoundedBelow_of_metricRicci_norm_le g 3 hR
  have hbase := volume_real_recentered_four_lower g hg (by simp) (δ := 1) (D := 1)
    zero_le_one le_rfl hv (by simpa using hlow) p hV hx hc (by linarith)
  simp only [Real.sqrt_one,one_mul] at hbase
  have hVH : w ≤ (riemannianVolumeMeasure (𝓡 4) M H).real (riemannianBallOf H x 1) := by
    rw [show (riemannianVolumeMeasure (𝓡 4) M H).real (riemannianBallOf H x 1) = _
      from volume_real_blowup_ball g x hc 1,mul_one,finrank_euclideanSpace_fin]
    apply le_trans _ (mul_le_mul_of_nonneg_left hbase (pow_nonneg (inv_nonneg.mpr hc.le) _))
    dsimp only [w]
    apply le_of_eq
    field_simp
  have hb := HK M H (hg.scaleMetric _ _) x hRH hVH
  rw [hB',lintegral_curvature_scale_four g c⁻¹ (inv_pos.mpr hc) B] at hb
  change (∫⁻ y in riemannianBallOf G x 2, ENNReal.ofReal (riemannCurvatureNorm G y)
    ∂riemannianVolumeMeasure (𝓡 4) M G) ≤ _
  rw [hB,lintegral_curvature_scale_four g s⁻¹ (inv_pos.mpr hs) B,
    show s⁻¹^2 = 4*(c⁻¹^2) by dsimp [c]; field_simp; ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),mul_assoc]
  exact_mod_cast mul_le_mul' (le_refl (4:ℝ≥0∞)) hb

end DifferentialGeometry.FourManifold
