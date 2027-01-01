/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannianChildren
import RicciFlow.Geometry.Comparison.CurvatureVolumeExpChart
import RicciFlow.Geometry.Curvature.Metric.NormScaling
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Pseudolocality.CurvatureVolume.Pullback
import RicciFlow.Geometry.Metric.ExponentialNaturality
import RicciFlow.Geometry.Exponential.Scaling
import RicciFlow.Geometry.Metric.ModelChange
import DifferentialGeometry.Analysis.Integration.Measure.ModelChange
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness
import DifferentialGeometry.Geometry.Metric.Completeness.ConnectedComponent
import DifferentialGeometry.Geometry.Metric.CompletenessPullback

/-! # The normal chart child of the one-slice uniform chart

`SliceChartNormalChartStatement`, from
`RicciFlow.Geometry.Comparison.exists_exp_normal_chart_of_unit_curvature_volume`
applied in the model `𝓘(ℝ, E).transContinuousLinearEquiv e` to the rescaled metric
`G = r⁻² g₄`, `g₄ = g.transContinuousLinearEquiv e`, with distortion
`η = min (θ / 3) 1`, so that `(1 - η)² ≥ 1 - θ` and `(1 + η)² ≤ 1 + θ`.

* Curvature, distance and volume pass from `g` to `g₄` unchanged
  (`curvatureNorm_pullbackCross`, `riemannianEDistOf_pullbackMetricCross`,
  `riemannianVolumeMeasure_transContinuousLinearEquiv`), and scale to `G` as usual.
* The chart is `ψ(v) = Φ(r⁻¹ v)`, with `Φ = exp^G_x ∘ normalFrame G x` on its ball.
  The exponential map does not see the constant factor (`expMap_scaleMetric`), and
  `exp^{g₄}_x a = exp^g_x (e⁻¹ a)` (`expMap_pullbackCross`), so
  `ψ = exp^g_x ∘ L` with `L v = e⁻¹ (normalFrame G x (r⁻¹ v))`, a `g`-isometry.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **The normal chart child.** -/
theorem sliceChartNormalChart : SliceChartNormalChartStatement.{u, uE} := by
  intro c θ hc hθ
  set η : ℝ := min (θ / 3) 1 with hηdef
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηθ : η ≤ θ / 3 := min_le_left _ _
  refine ⟨RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius 4 c η hη,
    (RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius_bounds (by norm_num) hc hη).1, ?_⟩
  intro E _ _ _ hE M _ _ _ _ _ _ _ _ mM hBorel g e x r hr hcurv hvol g4
  obtain rfl : mM = borel M := hBorel.measurable_eq
  have hF4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  let _ : ((𝓘(ℝ, E)).transContinuousLinearEquiv e).Boundaryless :=
    RicciFlow.Geometry.Metric.boundaryless_modelChange (I := 𝓘(ℝ, E)) e
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by rw [hF4]; norm_num⟩
  let Φe : M ≃ₘ⟮𝓘(ℝ, E), (𝓘(ℝ, E)).transContinuousLinearEquiv e⟯ M :=
    e.toTransContinuousLinearEquiv 𝓘(ℝ, E) M
  set s : ℝ := r⁻¹ ^ 2 with hsdef
  have hs : 0 < s := by positivity
  have hsq : Real.sqrt s = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  set G := scaleMetric s hs g4 with hGdef
  -- completeness
  have hgC : RiemannianMetricComplete g :=
    DifferentialGeometry.Geometry.RiemannianMetricComplete.to_canonical g
      (DifferentialGeometry.Geometry.riemannianMetricComplete_of_compact g)
  have hg4C : RiemannianMetricComplete g4 :=
    DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hgC Φe.symm
  have hGC : RiemannianMetricComplete G := hg4C.scaleMetric s hs
  -- balls
  have hedist : ∀ y, riemannianEDistOf g4 x y = riemannianEDistOf g x y := fun y =>
    RicciFlow.Geometry.Metric.modelChangeMetric_edist e g x y
  have hball : ∀ t : ℝ, riemannianBallOf G x t =
      {y | riemannianEDistOf g x y < ENNReal.ofReal (r * t)} := by
    intro t
    have h := DifferentialGeometry.riemannianBallOf_scaleMetric s hs g4 x (r * t)
    rw [hsq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h
    rw [h]
    ext y
    simp only [riemannianBallOf, mem_ofPred_eq, hedist]
  -- curvature
  have hRmG : ∀ y ∈ riemannianBallOf G x 1,
      Real.sqrt (normSq0S G y 4 (metricRm04At G y)) ≤ 1 := by
    intro y hy
    rw [hball, mul_one] at hy
    have h4 : Real.sqrt (normSq0S g4 y 4 (metricRm04At g4 y)) = curvDerivNorm 0 g y := by
      rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
      exact RicciFlow.Pseudolocality.curvatureNorm_pullbackCross g Φe.symm y
    rw [hGdef, RicciFlow.Geometry.Curvature.rmNorm_scaleMetric, h4]
    calc s⁻¹ * curvDerivNorm 0 g y ≤ s⁻¹ * s := by gcongr; exact hcurv y hy
      _ = 1 := inv_mul_cancel₀ hs.ne'
  -- volume
  have hvol4 : riemannianVolumeMeasure ((𝓘(ℝ, E)).transContinuousLinearEquiv e) M g4 =
      riemannianVolumeMeasure 𝓘(ℝ, E) M g :=
    riemannianVolumeMeasure_transContinuousLinearEquiv g e
  have hvolG : ENNReal.ofReal c ≤ riemannianVolumeMeasure
      ((𝓘(ℝ, E)).transContinuousLinearEquiv e) M G (riemannianBallOf G x 1) := by
    rw [hball, mul_one, hGdef, volume_scale_apply, hsq, hF4, hvol4]
    calc ENNReal.ofReal c = ENNReal.ofReal r⁻¹ ^ 4 * ENNReal.ofReal (c * r ^ 4) := by
          rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hr.le), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ _ := by gcongr
  obtain ⟨Φ, hsrc, -, hΦ0, hΦexp, hΦd⟩ :=
    RicciFlow.Geometry.Comparison.exists_exp_normal_chart_of_unit_curvature_volume
      G hGC x hc hη hη1 hRmG hvolG
  simp only [hF4] at hsrc hΦexp hΦd
  set ρ := RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius 4 c η hη with hρdef
  -- the chart
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  let Dl : EuclideanSpace ℝ (Fin 4) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4)) r⁻¹
      hr').toContinuousLinearEquiv.toDiffeomorph
  let ψ := Dl.toPartialDiffeomorph.trans Φ
  have hψ : ∀ v, ψ v = Φ (r⁻¹ • v) := fun v => rfl
  let nf := normalFrame G x
  let nfL : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := nf.toContinuousLinearMap
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
    (e.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] E).comp
      (nfL.comp
        (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))))
  have hLv : ∀ v, L v = e.symm (nf (r⁻¹ • v)) := fun v => rfl
  have hmemΦ : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ * r),
      r⁻¹ • v ∈ Φ.source := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [hsrc, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
    linarith [mul_comm ρ r]
  have hG4 : ∀ (y : M) (a : TangentSpace ((𝓘(ℝ, E)).transContinuousLinearEquiv e) y),
      g4.inner y a a = s⁻¹ * G.inner y a a := by
    intro y a
    rw [hGdef, scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hθlo : 1 - θ ≤ (1 - η) ^ 2 := by nlinarith
  have hθhi : (1 + η) ^ 2 ≤ 1 + θ := by nlinarith
  refine ⟨ψ, L, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hLv, ← SmoothRiemannianMetric.transContinuousLinearEquiv_inner g e x, hG4,
      normalFrame_normSq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hsdef]
    field_simp
  · rw [hψ, smul_zero, hΦ0]
  · intro v hv
    exact ⟨mem_univ _, hmemΦ v hv⟩
  · intro v hv
    have hz : r⁻¹ • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ := hsrc ▸ hmemΦ v hv
    rw [hψ, hΦexp _ hz, hGdef, RicciFlow.Geometry.Exponential.expMap_scaleMetric]
    have hnat := RicciFlow.Geometry.Metric.expMap_pullbackCross g Φe.symm hg4C x
      (nf (r⁻¹ • v))
    have hid : mfderiv ((𝓘(ℝ, E)).transContinuousLinearEquiv e) 𝓘(ℝ, E)
        (Φe.symm : M → M) x = e.symm.toContinuousLinearMap :=
      DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv (I := 𝓘(ℝ, E)) e x
    rw [hid] at hnat
    exact hnat
  · intro v hv ev
    have hmem := hmemΦ v hv
    have hz : r⁻¹ • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ := hsrc ▸ hmem
    have hΦm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((𝓘(ℝ, E)).transContinuousLinearEquiv e) Φ (r⁻¹ • v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e)
          Φ (r⁻¹ • v)) :=
      (Φ.mdifferentiableAt (by simp) hmem).hasMFDerivAt
    have hDm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun w : EuclideanSpace ℝ (Fin 4) => r⁻¹ • w) v
        (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id v).const_smul r⁻¹)
    have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓘(ℝ, E)).transContinuousLinearEquiv e)
        ψ v ev = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          ((𝓘(ℝ, E)).transContinuousLinearEquiv e) Φ (r⁻¹ • v) (r⁻¹ • ev) := by
      rw [show (ψ : EuclideanSpace ℝ (Fin 4) → M) = (Φ : EuclideanSpace ℝ (Fin 4) → M) ∘
        (fun w : EuclideanSpace ℝ (Fin 4) => r⁻¹ • w) from rfl, (hΦm.comp v hDm).mfderiv]
      rfl
    rw [hmf, hψ, hG4]
    let w : EuclideanSpace ℝ (Fin 4) := ev
    obtain ⟨h1, h2⟩ := hΦd _ hz (r⁻¹ • w)
    have hn : ‖r⁻¹ • w‖ ^ 2 = s * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hsdef]
      ring
    rw [hn] at h1 h2
    have hev : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    change (1 - θ) * ‖w‖ ^ 2 ≤ _ ∧ _ ≤ (1 + θ) * ‖w‖ ^ 2
    constructor
    · calc (1 - θ) * ‖w‖ ^ 2 ≤ (1 - η) ^ 2 * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hθlo hev
        _ = s⁻¹ * ((1 - η) ^ 2 * (s * ‖w‖ ^ 2)) := by field_simp
        _ ≤ _ := by gcongr; exact h1
    · calc _ ≤ s⁻¹ * ((1 + η) ^ 2 * (s * ‖w‖ ^ 2)) := by gcongr; exact h2
        _ = (1 + η) ^ 2 * ‖w‖ ^ 2 := by field_simp
        _ ≤ (1 + θ) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hθhi hev

end RicciFlow.Bamler.Structure
