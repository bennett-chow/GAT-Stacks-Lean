/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeLowerBound
import RicciFlow.Geometry.Comparison.NormalCoordinateError
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallImage

/-!
# Quantitative normal charts from local curvature and volume

The chart covers the genuine ambient metric ball. Its radius depends only on
dimension, the positive volume bound, and the requested distortion. This is
geometric chart control; it does not assert an isoperimetric inequality.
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

/-- Dimension, volume and error are fixed before all geometric data. -/
def curvatureVolumeChartRadius (n : ℕ) (v η : ℝ) (hη : 0 < η) : ℝ :=
  min (Classical.choose (exists_uniform_jacobi_error_scale n zero_lt_one zero_le_one hη))
    (min (curvatureVolumeRadius n) (curvatureVolumeInjectivityConstant n v / 2))

theorem curvatureVolumeChartRadius_bounds {n : ℕ} (hn : 0 < n)
    {v η : ℝ} (hv : 0 < v) (hη : 0 < η) :
    0 < curvatureVolumeChartRadius n v η hη ∧
      curvatureVolumeChartRadius n v η hη ≤ 1 ∧
      curvatureVolumeChartRadius n v η hη < curvatureVolumeInjectivityConstant n v ∧
      curvatureVolumeChartRadius n v η hη ≤ curvatureVolumeRadius n := by
  have he := Classical.choose_spec (exists_uniform_jacobi_error_scale n
    (R := 1) (K := 1) zero_lt_one zero_le_one hη)
  have hR := (curvatureVolumeRadius_bounds n).1
  have hj := curvatureVolumeInjectivityConstant_pos hn hv
  exact ⟨lt_min he.1 (lt_min hR (half_pos hj)), (min_le_left _ _).trans he.2.1,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hj),
    (min_le_right _ _).trans (min_le_left _ _)⟩

theorem curvatureVolumeChartRadius_error (n : ℕ) (v η : ℝ) (hη : 0 < η)
    {s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ curvatureVolumeChartRadius n v η hη) :
    gronwallBound 0 (max (Real.sqrt (n : ℝ) * 1 * s ^ 2) 1)
      (Real.sqrt (n : ℝ) * 1 * s ^ 2) 1 ≤ η := by
  have he := Classical.choose_spec (exists_uniform_jacobi_error_scale n
    (R := 1) (K := 1) zero_lt_one zero_le_one hη)
  exact he.2.2 s hs (hsr.trans (min_le_left _ _))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- A genuine normal chart with arbitrarily small quadratic distortion,
derived from the actual curvature and volume of the unit ball. -/
theorem exists_normal_chart_of_unit_curvature_volume
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (p : M)
    {v η : ℝ} (hv : 0 < v) (hη : 0 < η) (hη1 : η ≤ 1)
    (hRm : ∀ y ∈ riemannianBallOf g p 1,
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ 1)
    (hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1)) :
    let r := curvatureVolumeChartRadius (Module.finrank ℝ E) v η hη
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball (0 : E) r ∧ Φ.target = riemannianBallOf g p r ∧ Φ 0 = p ∧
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
  refine ⟨C.hom, C.source_eq, ?_, ?_, ?_⟩
  · rw [C.target_eq, intrinsicFramedExp_image_ball g hEnorm p]
    ext x
    rw [Metric.mem_eball, edist_comm, IsRiemannianManifold.out (I := I)]
    rfl
  · rw [C.hom_eq (Metric.mem_ball.mpr (by simpa using hr))]
    exact intrinsicFrame_zero (I := I) g hEnorm p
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
