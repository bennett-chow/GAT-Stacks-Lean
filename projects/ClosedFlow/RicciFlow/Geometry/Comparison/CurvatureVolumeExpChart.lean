/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeChart
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement

/-!
# Quantitative normal charts that are the actual exponential map

`exists_normal_chart_of_unit_curvature_volume` with one more conclusion: on its
ball, the chart is `exp_p ∘ normalFrame g p`, the actual exponential map composed
with the canonical orthonormal frame. The proof is that of the original theorem
(`CurvatureVolumeChart.lean`), with the agreement `expMap = expMapIntrinsic` added.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuine normal chart with arbitrarily small quadratic distortion, derived from the
actual curvature and volume of the unit ball, which is `exp_p ∘ normalFrame g p` on its
source ball. -/
theorem exists_exp_normal_chart_of_unit_curvature_volume
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (p : M)
    {v η : ℝ} (hv : 0 < v) (hη : 0 < η) (hη1 : η ≤ 1)
    (hRm : ∀ y ∈ riemannianBallOf g p 1,
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ 1)
    (hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1)) :
    let r := curvatureVolumeChartRadius (Module.finrank ℝ E) v η hη
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) r ∧ Φ.target = riemannianBallOf g p r ∧ Φ 0 = p ∧
      (∀ z ∈ Metric.ball (0 : E) r, Φ z = expMap g p (normalFrame g p z)) ∧
      ∀ z ∈ Metric.ball (0 : E) r, ∀ w : E,
        (1 - η) ^ 2 * ‖w‖ ^ 2 ≤
          g.inner (Φ z) (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w) ∧
        g.inner (Φ z) (mfderiv 𝓘(ℝ, E) I Φ z w) (mfderiv 𝓘(ℝ, E) I Φ z w) ≤
          (1 + η) ^ 2 * ‖w‖ ^ 2 := by
  let n := Module.finrank ℝ E
  let r := curvatureVolumeChartRadius n v η hη
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨hr, hr1, hrj, hrR⟩ := curvatureVolumeChartRadius_bounds hn hv hη
  have hj := intrinsicInjectivityRadiusOf_ge_curvatureVolumeConstant g hc p hRm hvol
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let _ : @CompleteSpace M metricSpace.toUniformSpace := hc.complete
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x w
  change ENNReal.ofReal (curvatureVolumeInjectivityConstant n v) ≤
    intrinsicInjRadius g hEnorm p at hj
  have hcurv : ∀ y, riemannianEDist I p y < ENNReal.ofReal 1 →
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ 1 :=
    fun y hy => hRm y hy
  have hlocal := intrinsicFrame_localOn_of_local_curvature g hEnorm p zero_le_one
    hr1 hcurv (fun a ha har => curvatureVolumeRadius_jacobi_error n ha (har.trans hrR))
  have hinj := intrinsicInjOn_ball g hEnorm p
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr hrj).trans_le hj)
  obtain ⟨C⟩ := exists_intrinsic_ball_chart g hEnorm p hlocal hinj
  refine ⟨C.hom, C.source_eq, ?_, ?_, ?_, ?_⟩
  · rw [C.target_eq, intrinsicFramedExp_image_ball g hEnorm p]
    ext x
    rw [Metric.mem_eball, edist_comm, IsRiemannianManifold.out (I := I)]
    rfl
  · rw [C.hom_eq (Metric.mem_ball.mpr (by simpa using hr))]
    exact intrinsicFrame_zero (I := I) g hEnorm p
  · intro z hz
    rw [C.hom_eq hz, expMap_eq_expMapIntrinsic g hEnorm p]
    rfl
  · intro z hz w
    have hev : (C.hom : E → M) =ᶠ[𝓝 z] intrinsicFramedExp g hEnorm p :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) (fun q hq => C.hom_eq hq)
    have hD := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I) hev
    have hpoint : (C.hom.toPartialEquiv z : M) = intrinsicFramedExp g hEnorm p z := C.hom_eq hz
    rw [show C.hom z = intrinsicFramedExp g hEnorm p z from C.hom_eq hz, hD, hpoint]
    have hcast : (tangentSpaceCast I (intrinsicFramedExp g hEnorm p z)
        (intrinsicFramedExp g hEnorm p z) : TangentSpace I (intrinsicFramedExp g hEnorm p z) →L[ℝ]
          TangentSpace I (intrinsicFramedExp g hEnorm p z)) = ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro a
      rfl
    rw [hcast]
    have hzr : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hm := intrinsicFrameMetric_bounds_of_local_curvature_error g hEnorm p
      zero_le_one hη.le hη1 hcurv (hzr.trans_le hr1)
      (curvatureVolumeChartRadius_error n v η hη (norm_nonneg _) hzr.le) w
    change (1 - η) ^ 2 * ‖w‖ ^ 2 ≤ g.inner (intrinsicFramedExp g hEnorm p z)
      (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z w)
      (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z w) ∧
      g.inner (intrinsicFramedExp g hEnorm p z)
      (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z w)
      (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z w) ≤ (1 + η) ^ 2 * ‖w‖ ^ 2 at hm
    simpa only [ContinuousLinearMap.id_comp] using hm

end RicciFlow.Geometry.Comparison
