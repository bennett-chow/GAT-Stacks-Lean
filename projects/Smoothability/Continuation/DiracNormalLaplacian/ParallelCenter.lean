import Continuation.DiracNativeRadialGauge.NativeRadial
import Continuation.DiracNormalLaplacian.NormalTrace

/-! Vanishing of the original connection derivative and Laplacian of radial transport. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- Original normalized radial parallel transport has zero covariant first derivative
and zero raw connection Laplacian at the center. The second conclusion uses the actual
normal-coordinate trace and the first jet of the same original radial gauge. -/
theorem spinor_radial_transport_center_derivative_laplacian :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      R p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => R z u) y (mgradient I (normalPhase p U) y) = 0) →
      (∀ u : s.spinorCore.Fiber p, s.spinConnection (fun y => R y u) p = 0) ∧
      ∀ u : s.spinorCore.Fiber p,
        rawBundleConnLap s.metric s.spinConnection (fun y => R y u) p = 0 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW R hR₀ hR hpar
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  obtain ⟨P, hcoord, hP, hP₀, _, hzero, hjet⟩ :=
    s.exists_radial_gauge_of_spinor_transport p hU hW hpW R hR₀ hR hpar
  let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
  have hA₀ : A 0 = 0 := hzero
  have he : p ∈ e.baseSet := s.smoothFrameLiftCover.mem_cover p
  have hinj : Function.Injective (e.continuousLinearMapAt ℝ p) := by
    rw [← e.coe_continuousLinearEquivAt_eq' (R := ℝ) he]
    exact (e.continuousLinearEquivAt ℝ p he).injective
  have hf₀ : f 0 = p := riemannianExp_zero p
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    contMDiffAt_riemannianExp (hU.subset_expDomain hU.zero_mem)
  have hAd : DifferentiableAt ℝ A 0 :=
    differentiableAt_gaugeTransformConnectionForm
      ((contDiffAt_chartConnectionForm s.spinConnection s.spinConnection_contMDiff e hf
        (hf₀.symm ▸ he)).differentiableAt (by simp)) (hP.of_le (by simp))
  have hσ (u : s.spinorCore.Fiber p) :
      ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p :=
    (hR u).contMDiffAt (hW.mem_nhds hpW)
  have hu (u : s.spinorCore.Fiber p) :
      (fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (R (f v) u))) =ᶠ[𝓝 0]
        (fun _ => e.continuousLinearMapAt ℝ p u) := by
    filter_upwards [hcoord] with v hv
    have hvu := congrArg (fun L : S →L[ℝ] S => L (e.continuousLinearMapAt ℝ p u)) hv
    change P v (e.continuousLinearMapAt ℝ p u) = e.continuousLinearMapAt ℝ (f v)
      (R (f v) (e.symmL ℝ p (e.continuousLinearMapAt ℝ p u))) at hvu
    rw [e.symmL_continuousLinearMapAt he] at hvu
    rw [← hvu]
    exact (P v).symm_apply_apply _
  constructor
  · intro u
    apply ContinuousLinearMap.ext
    intro X
    apply hinj
    simp only [zero_apply, map_zero]
    have h := chartGauge_covariantDerivative s.spinConnection e
      (hf.mdifferentiableAt (by simp)) (hf₀.symm ▸ (hσ u).mdifferentiableAt (by simp))
      (hf₀.symm ▸ he) P (hP.differentiableAt (by simp)) X
    have hdir : mfderiv 𝓘(ℝ, TangentSpace I p) I f 0
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, TangentSpace I p)) 0).symm X) = X :=
      mfderiv_riemannianExp_apply_zero p X
    rw [hdir, hf₀, hP₀] at h
    change e.continuousLinearMapAt ℝ p (s.spinConnection (fun y => R y u) p X) =
      connectionFormCovDeriv A
        (fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (R (f v) u))) X 0 at h
    rw [h, connectionFormCovDeriv, (hu u).fderiv_eq, hA₀]
    simp only [fderiv_const_apply, zero_apply, zero_add]
  · intro u
    apply hinj
    rw [map_zero]
    have h := SpinSpinCCompatibility.spinor_rawLaplacian_eq_gauge_normal_trace s p hU e he
      (fun y => R y u) ((hσ u).of_le (by simp)) P (hP.of_le (by simp))
    rw [hP₀] at h
    change e.continuousLinearMapAt ℝ p
      (rawBundleConnLap s.metric s.spinConnection (fun y => R y u) p) = _ at h
    rw [h]
    apply Finset.sum_eq_zero
    intro i _
    let X := smoothOrthoFrame s.metric p i p
    let u₀ := e.continuousLinearMapAt ℝ p u
    let q := fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (R (f v) u))
    have hq : q =ᶠ[𝓝 0] fun _ => u₀ := hu u
    have hfirst : connectionFormCovDeriv A q X =ᶠ[𝓝 0] (fun v => A v X u₀) := by
      filter_upwards [hq.eventuallyEq_nhds] with v hv
      simp only [connectionFormCovDeriv, hv.fderiv_eq, hv.self_of_nhds,
        fderiv_const_apply, zero_apply, zero_add]
    have hd := ((hAd.hasFDerivAt.clm_apply (hasFDerivAt_const X 0)).clm_apply
      (hasFDerivAt_const u₀ 0)).fderiv
    change connectionFormCovDeriv A (connectionFormCovDeriv A q X) X 0 = 0
    rw [connectionFormCovDeriv, hfirst.fderiv_eq, hd, hA₀]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add, add_zero]
    have hj := hjet X X u₀
    simpa only [s.spinConnection.curvatureTensor_self, LinearMap.zero_apply,
      map_zero, smul_zero] using hj

end Smoothability.TangentSpinLift
