/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.LocalVolumeRadius
import DifferentialGeometry.Geometry.Exponential.IntrinsicBallVolume
import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! # Base-ball volume from local curvature and base injectivity only -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison
/-- The pinned positive coefficient is exactly the blueprint's
2^(-n/2) times the Euclidean unit-ball volume. -/
theorem intrinsicBallVolumeCoeff_eq_blueprint (n : ℕ) :
    intrinsicBallVolumeCoeff n = (2 : ℝ) ^ (-(n : ℝ) / 2) *
      (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
  unfold intrinsicBallVolumeCoeff
  congr 1
  rw [one_div_pow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The radius depends only on n, K and j. Curvature is bounded only on the
unit base ball, and injectivity is bounded only at the basepoint; infinite
injectivity is allowed. The volume is the actual metric volume of that ball. -/
theorem base_ball_volume_lower_bound_of_injectivity
    {K j : ℝ} (hK : 0 ≤ K) (hj : 0 < j)
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (hRm : ∀ y ∈ riemannianBallOf g p 1,
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ K)
    (hInj : ENNReal.ofReal j ≤ intrinsicInjectivityRadiusOf g hcomplete p) :
    let rho := localVolumeRadius (Module.finrank ℝ E) K j hK
    let v0 := intrinsicBallVolumeCoeff (Module.finrank ℝ E) * rho ^ Module.finrank ℝ E
    0 < rho ∧ rho ≤ 1 ∧ 0 < v0 ∧ ENNReal.ofReal v0 ≤
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p rho) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos
    (R := ℝ) (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let _ : @CompleteSpace M metricSpace.toUniformSpace := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  change ENNReal.ofReal j ≤ intrinsicInjRadius g hEnorm p at hInj
  let rho := localVolumeRadius (Module.finrank ℝ E) K j hK
  obtain ⟨hr, hr1, hrj⟩ := localVolumeRadius_bounds (Module.finrank ℝ E) hK hj
  refine ⟨hr, hr1, mul_pos (intrinsicBallVolumeCoeff_pos _) (pow_pos hr _), ?_⟩
  have herror := fun s hs hsr => localVolumeRadius_jacobi_error
    (Module.finrank ℝ E) hK (j := j) (s := s) hs hsr
  have hcurv : ∀ y : M, riemannianEDist I p y < ENNReal.ofReal 1 →
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ K :=
    fun y hy => hRm y hy
  have hlocal := intrinsicFrame_localOn_of_local_curvature g hEnorm p hK hr1 hcurv herror
  have hinj := intrinsicInjOn_ball g hEnorm p
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mpr hrj).trans_le hInj)
  obtain ⟨C⟩ := exists_intrinsic_ball_chart g hEnorm p hlocal hinj
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toPartialEquiv := C.hom.toPartialEquiv
      open_source := C.hom.open_source
      open_target := C.hom.open_target
      contMDiffOn_toFun := C.hom.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := C.hom.contMDiffOn_invFun.of_le (by simp) }
  have hsource : Metric.ball (0 : E) rho ⊆ Ψ.source := by
    change Metric.ball (0 : E) rho ⊆ C.hom.source
    rw [C.source_eq]
  have hhalf : ∀ z ∈ Metric.ball (0 : E) rho, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner (Ψ z)
        (mfderiv 𝓘(ℝ, E) I Ψ z v) (mfderiv 𝓘(ℝ, E) I Ψ z v) := by
    intro z hz v
    have hev : (Ψ : E → M) =ᶠ[nhds z] intrinsicFramedExp g hEnorm p :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
        (fun q hq => C.hom_eq hq)
    have hD := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I) hev
    have hpoint : (Ψ.toPartialEquiv z : M) = intrinsicFramedExp g hEnorm p z := C.hom_eq hz
    rw [show Ψ z = intrinsicFramedExp g hEnorm p z from C.hom_eq hz, hD, hpoint]
    have hcast :
        (tangentSpaceCast I (intrinsicFramedExp g hEnorm p z)
            (intrinsicFramedExp g hEnorm p z) :
          TangentSpace I (intrinsicFramedExp g hEnorm p z) →L[ℝ]
            TangentSpace I (intrinsicFramedExp g hEnorm p z)) =
        ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro w
      rfl
    rw [hcast]
    have hzr : ‖z‖ < rho := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hm := (intrinsicFrameMetric_bounds_of_local_curvature g hEnorm p hK hcurv
      (hzr.trans_le hr1) (herror ‖z‖ (norm_nonneg _) hzr.le) v).1
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner (intrinsicFramedExp g hEnorm p z)
      (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z v)
      (mfderiv 𝓘(ℝ, E) I (intrinsicFramedExp g hEnorm p) z v) at hm
    simpa only [ContinuousLinearMap.id_comp] using hm
  have himage := riemannianVolumeMeasure_image_ge_of_inner_half
    g Ψ measurableSet_ball hsource hhalf
  have hsub : Ψ '' Metric.ball (0 : E) rho ⊆ riemannianBallOf g p rho := by
    rintro y ⟨z, hz, rfl⟩
    change C.hom z ∈ riemannianBallOf g p rho
    rw [C.hom_eq hz]
    have h := intrinsicFrame_mem_eball g hEnorm p
      (show ‖z‖ < rho by simpa only [Metric.mem_ball, dist_zero_right] using hz)
    change edist (intrinsicFramedExp g hEnorm p z) p < ENNReal.ofReal rho at h
    rw [edist_comm, IsRiemannianManifold.out (I := I)] at h
    exact h
  have hfactor :
      ENNReal.ofReal (intrinsicBallVolumeCoeff (Module.finrank ℝ E) * rho ^ Module.finrank ℝ E) =
        ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ Module.finrank ℝ E)) *
          (volume : Measure E) (Metric.ball (0 : E) rho) := by
    rw [ENNReal.ofReal_mul (intrinsicBallVolumeCoeff_pos _).le,
      ENNReal.ofReal_pow hr.le, intrinsicBallVolumeCoeff,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), InnerProductSpace.volume_ball]
    ac_rfl
  rw [hfactor]
  exact himage.trans (measure_mono hsub)

end RicciFlow.Geometry.Comparison
