/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodScales.Window
import RicciFlow.CheegerNaber2015.VolumeScales.GeometryNoncollapse
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Volume-ratio pinching in the actual metric blowup -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers Integral.Measure Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem volume_real_blowup_ball (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ} (hc : 0 < c)
    (s : ℝ) :
    let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
    (riemannianVolumeMeasure I M G).real (riemannianBallOf G x s) =
      c⁻¹ ^ Module.finrank ℝ E * (riemannianVolumeMeasure I M g).real
        (riemannianBallOf g x (c*s)) := by
  let d := c⁻¹^2
  have hd : 0 < d := sq_pos_of_pos (inv_pos.mpr hc)
  let G := scaleMetric d hd g
  have hD : Real.sqrt d = c⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hc.le)
  have hB := riemannianBallOf_scaleMetric d hd g x (c*s)
  rw [hD,inv_mul_cancel_left₀ hc.ne'] at hB
  change (riemannianVolumeMeasure I M G).real (riemannianBallOf G x s) = _
  rw [hB,show riemannianVolumeMeasure I M G = _ from volume_scaleMetric d hd g,
    measureReal_ennreal_smul_apply,ENNReal.toReal_pow,hD,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)]

/-- Under metric blowup by c⁻², model curvature k becomes c²k. The pinching
threshold is dimensionless and stays the same. -/
theorem logVolumeRatio_blowup (g : SmoothRiemannianMetric I M) (x : M)
    (hn : 1 ≤ Module.finrank ℝ E) {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (s : ℝ) :
    let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
    logVolumeRatio G (c^2*k) x s = logVolumeRatio g k x (c*s) := by
  let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
  let n := Module.finrank ℝ E
  have hmod := modelVolume_neg_sq_scale (c*Real.sqrt k) c s n
    (mul_nonneg hc.le (Real.sqrt_nonneg _)) hc hn
  rw [mul_div_cancel_left₀ _ hc.ne',Real.sq_sqrt hk,mul_pow,Real.sq_sqrt hk] at hmod
  change -Real.log ((riemannianVolumeMeasure I M G).real (riemannianBallOf G x s) /
    modelVolume (-(c^2*k)) n s) = -Real.log
      ((riemannianVolumeMeasure I M g).real (riemannianBallOf g x (c*s)) / modelVolume (-k) n (c*s))
  rw [volume_real_blowup_ball g x hc,hmod,inv_pow]
  congr 2
  ring

theorem annularVolumeDrop_blowup (g : SmoothRiemannianMetric I M) (x : M)
    (hn : 1 ≤ Module.finrank ℝ E) {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
    annularVolumeDrop G (c^2*k) x 1 = annularVolumeDrop g k x c := by
  simp only [annularVolumeDrop,logVolumeRatio_blowup g x hn hc hk,mul_one,
    mul_comm c 4,div_eq_mul_inv,one_mul]

variable [I.Boundaryless] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- Every selected good four-dimensional ball retains noncollapse and its volume pinching
at unit scale, while its Ricci norm decays quadratically. -/
theorem blowup_good_volume_data (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : Module.finrank ℝ E = 4) (p : M) {v η : ℝ} (hv : 0 < v)
    (hvol : v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1))
    (hRic : ∀ y : M, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ 3)
    {x : M} (hx : x ∈ riemannianBallOf g p 2) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hgood : annularVolumeDrop g 1 x c < η) :
    let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
    (∀ y : M, Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ 3*c^2) ∧
    v/(3^4*Real.exp 9) ≤ (riemannianVolumeMeasure I M G).real (riemannianBallOf G x 1) ∧
    annularVolumeDrop G (c^2) x 1 < η := by
  let G := scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) g
  have hRic' := ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic
  refine ⟨fun y => ?_,?_,?_⟩
  · rw [metricRicci_norm_scale,inv_pow,inv_inv,mul_comm 3]
    exact mul_le_mul_of_nonneg_left (hRic y) (sq_nonneg c)
  · have hb := volume_real_recentered_four_lower g hg hn (δ := 1) (D := 1) zero_le_one le_rfl hv
      (by simpa using hRic') p hvol hx hc (by linarith)
    simp only [Real.sqrt_one,one_mul] at hb
    rw [volume_real_blowup_ball g x hc,mul_one,hn]
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (pow_nonneg (inv_nonneg.mpr hc.le) _))
    rw [inv_pow]
    apply le_of_eq
    field_simp
  · simpa only [mul_one] using
      (annularVolumeDrop_blowup g x (by omega) hc zero_le_one).trans_lt hgood

end DifferentialGeometry.FourManifold
