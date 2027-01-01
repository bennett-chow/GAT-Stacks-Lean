/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeExpChart
import RicciFlow.Geometry.Curvature.Metric.NormScaling
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Geometry.Exponential.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness
import DifferentialGeometry.Geometry.Metric.Completeness.ConnectedComponent

/-! # A normal chart at scale `r`, any dimension, in the model space itself

General-dimension form of `sliceChartNormalChart` (`SliceChartUniformChartRiemannianChart`),
with the chart domain the model space `E` itself (so no change of model is needed). From
`|Rm| ≤ r⁻²` on `B(x, r)` and `vol B(x, r) ≥ c rⁿ`, the rescaled metric `G = r⁻² g` has
`|Rm| ≤ 1` and `vol ≥ c` on its unit ball, and
`RicciFlow.Geometry.Comparison.exists_exp_normal_chart_of_unit_curvature_volume` gives a
`(1 ± η)` normal chart `Φ = exp^G_x ∘ normalFrame G x`. The chart `ψ(v) = Φ(r⁻¹ v)` equals
`exp^g_x ∘ L` with `L v = normalFrame G x (r⁻¹ v)` a `g`-isometry, and is `(1 ± θ)` for `g`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Normal chart at scale `r`, dimension `n`.** A `(1 ± θ)` chart of radius `ρ₀ r` from
`|Rm| ≤ r⁻²` and `vol B(x, r) ≥ c rⁿ`, which is `exp_x ∘ L` on its ball for a `g`-isometry
`L : E → T_x M`. -/
theorem fiberChartNormalChartGen {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : 0 < Module.finrank ℝ E) {c θ : ℝ} (hc : 0 < c)
    (hθ : 0 < θ) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
      (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (r : ℝ), 0 < r →
    (∀ y : M, riemannianEDistOf g x y < ENNReal.ofReal r → curvDerivNorm 0 g y ≤ r⁻¹ ^ 2) →
    ENNReal.ofReal (c * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) M g {y | riemannianEDistOf g x y < ENNReal.ofReal r} →
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞, ∃ L : E →L[ℝ] E,
      (∀ v, g.inner x (L v) (L v) = ‖v‖ ^ 2) ∧
      ψ 0 = x ∧ Metric.ball 0 (ρ₀ * r) ⊆ ψ.source ∧
      (∀ v ∈ Metric.ball (0 : E) (ρ₀ * r),
        ψ v = expMap g x (show TangentSpace 𝓘(ℝ, E) x from L v)) ∧
      (∀ v ∈ Metric.ball (0 : E) (ρ₀ * r), ∀ ev : E,
        (1 - θ) * ‖ev‖ ^ 2 ≤ g.inner (ψ v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v ev) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v ev) ∧
        g.inner (ψ v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v ev) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v ev) ≤
          (1 + θ) * ‖ev‖ ^ 2) := by
  set η : ℝ := min (θ / 3) 1 with hηdef
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηθ : η ≤ θ / 3 := min_le_left _ _
  set n := Module.finrank ℝ E with hndef
  refine ⟨RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius n c η hη,
    (RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius_bounds hn hc hη).1, ?_⟩
  intro M _ _ _ _ _ _ mM hBorel g x r hr hcurv hvol
  obtain rfl : mM = borel M := hBorel.measurable_eq
  let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  set s : ℝ := r⁻¹ ^ 2 with hsdef
  have hs : 0 < s := by positivity
  have hsq : Real.sqrt s = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  set G := scaleMetric s hs g with hGdef
  have hgC : RiemannianMetricComplete g :=
    DifferentialGeometry.Geometry.RiemannianMetricComplete.to_canonical g
      (DifferentialGeometry.Geometry.riemannianMetricComplete_of_compact g)
  have hGC : RiemannianMetricComplete G := hgC.scaleMetric s hs
  have hball : ∀ t : ℝ, riemannianBallOf G x t =
      {y | riemannianEDistOf g x y < ENNReal.ofReal (r * t)} := by
    intro t
    have h := DifferentialGeometry.riemannianBallOf_scaleMetric s hs g x (r * t)
    rw [hsq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h
    rw [h]
    rfl
  have hRmG : ∀ y ∈ riemannianBallOf G x 1,
      Real.sqrt (normSq0S G y 4 (metricRm04At G y)) ≤ 1 := by
    intro y hy
    rw [hball, mul_one] at hy
    have h4 : Real.sqrt (normSq0S g y 4 (metricRm04At g y)) = curvDerivNorm 0 g y :=
      (RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq g y).symm
    rw [hGdef, RicciFlow.Geometry.Curvature.rmNorm_scaleMetric, h4]
    calc s⁻¹ * curvDerivNorm 0 g y ≤ s⁻¹ * s := by gcongr; exact hcurv y hy
      _ = 1 := inv_mul_cancel₀ hs.ne'
  have hvolG : ENNReal.ofReal c ≤ riemannianVolumeMeasure 𝓘(ℝ, E) M G
      (riemannianBallOf G x 1) := by
    rw [hball, mul_one, hGdef, volume_scale_apply, hsq]
    calc ENNReal.ofReal c = ENNReal.ofReal r⁻¹ ^ n * ENNReal.ofReal (c * r ^ n) := by
          rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hr.le), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← mul_assoc, mul_comm (r⁻¹ ^ n) c, mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne',
            one_pow, mul_one]
      _ ≤ _ := by gcongr
  obtain ⟨Φ, hsrc, -, hΦ0, hΦexp, hΦd⟩ :=
    RicciFlow.Geometry.Comparison.exists_exp_normal_chart_of_unit_curvature_volume
      G hGC x hc hη hη1 hRmG hvolG
  set ρ := RicciFlow.Geometry.Comparison.curvatureVolumeChartRadius n c η hη with hρdef
  have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  let Dl : E ≃ₘ[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E r⁻¹ hr').toContinuousLinearEquiv.toDiffeomorph
  let ψ := Dl.toPartialDiffeomorph.trans Φ
  have hψ : ∀ v, ψ v = Φ (r⁻¹ • v) := fun v => rfl
  let nf := normalFrame G x
  let nfL : E →L[ℝ] E := nf.toContinuousLinearMap
  let L : E →L[ℝ] E := nfL.comp (r⁻¹ • ContinuousLinearMap.id ℝ E)
  have hLv : ∀ v, L v = nf (r⁻¹ • v) := fun v => rfl
  have hmemΦ : ∀ v ∈ Metric.ball (0 : E) (ρ * r), r⁻¹ • v ∈ Φ.source := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [hsrc, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr]
    linarith [mul_comm ρ r]
  have hGg : ∀ (y : M) (a : TangentSpace 𝓘(ℝ, E) y), g.inner y a a = s⁻¹ * G.inner y a a := by
    intro y a
    rw [hGdef, scaleMetric_inner, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hθlo : 1 - θ ≤ (1 - η) ^ 2 := by nlinarith
  have hθhi : (1 + η) ^ 2 ≤ 1 + θ := by nlinarith
  refine ⟨ψ, L, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hLv, hGg, normalFrame_normSq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      hsdef]
    field_simp
  · rw [hψ, smul_zero, hΦ0]
  · intro v hv
    exact ⟨mem_univ _, hmemΦ v hv⟩
  · intro v hv
    have hz : r⁻¹ • v ∈ Metric.ball (0 : E) ρ := hsrc ▸ hmemΦ v hv
    rw [hψ, hΦexp _ hz, hGdef, RicciFlow.Geometry.Exponential.expMap_scaleMetric]
    rfl
  · intro v hv ev
    have hmem := hmemΦ v hv
    have hz : r⁻¹ • v ∈ Metric.ball (0 : E) ρ := hsrc ▸ hmem
    have hΦm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (r⁻¹ • v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (r⁻¹ • v)) :=
      (Φ.mdifferentiableAt (by simp) hmem).hasMFDerivAt
    have hDm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => r⁻¹ • w) v
        (r⁻¹ • ContinuousLinearMap.id ℝ E) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id v).const_smul r⁻¹)
    have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ v ev =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (r⁻¹ • v) (r⁻¹ • ev) := by
      rw [show (ψ : E → M) = (Φ : E → M) ∘ (fun w : E => r⁻¹ • w) from rfl,
        (hΦm.comp v hDm).mfderiv]
      rfl
    rw [hmf, hψ, hGg]
    obtain ⟨h1, h2⟩ := hΦd _ hz (r⁻¹ • ev)
    have hn' : ‖r⁻¹ • ev‖ ^ 2 = s * ‖ev‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hsdef]
      ring
    rw [hn'] at h1 h2
    have hev : 0 ≤ ‖ev‖ ^ 2 := sq_nonneg _
    constructor
    · calc (1 - θ) * ‖ev‖ ^ 2 ≤ (1 - η) ^ 2 * ‖ev‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hθlo hev
        _ = s⁻¹ * ((1 - η) ^ 2 * (s * ‖ev‖ ^ 2)) := by field_simp
        _ ≤ _ := by gcongr
    · calc _ ≤ s⁻¹ * ((1 + η) ^ 2 * (s * ‖ev‖ ^ 2)) := by gcongr
        _ = (1 + η) ^ 2 * ‖ev‖ ^ 2 := by field_simp
        _ ≤ (1 + θ) * ‖ev‖ ^ 2 := mul_le_mul_of_nonneg_right hθhi hev

end RicciFlow.Bamler.Structure
