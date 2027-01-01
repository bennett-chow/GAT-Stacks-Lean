import Continuation.DiracNativeRadialGauge.RadialFrame
import Continuation.DiracNativeRadialGauge.CurvatureComparison
import Continuation.DiracRadialEquation.EndpointTransport
import Smoothability.Topology.TangentSpinConnectionRegularity

/-! The genuine radial gauge of the original spinor parallel transport. -/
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

/-- The original spinor transport, in original exponential coordinates, supplies a smooth
radial gauge with identity center and first jet equal to half the original spin curvature. -/
theorem exists_radial_gauge_of_spinor_transport :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) {U : Set (TangentSpace I a)}, IsNormalDomain I M a U →
    ∀ {W : Set M}, IsOpen W → a ∈ W →
    ∀ R : ∀ y, s.spinorCore.Fiber a →L[ℂ] s.spinorCore.Fiber y,
      R a = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber a) →
      (∀ u : s.spinorCore.Fiber a, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber a,
        s.spinConnection (fun z => R z u) y (mgradient I (normalPhase a U) y) = 0) →
      let e := s.spinorConnectionChart a
      let f := riemannianExp I M a
      ∃ P : TangentSpace I a → S ≃L[ℝ] S,
        (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 0]
          (fun v => (e.continuousLinearMapAt ℝ (f v)).comp
            (((R (f v)).restrictScalars ℝ).comp (e.symmL ℝ a))) ∧
        ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 ∧
        P 0 = ContinuousLinearEquiv.refl ℝ S ∧
        (∀ᶠ v in 𝓝 0,
          gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v v = 0) ∧
        gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P 0 = 0 ∧
        ∀ X Y : TangentSpace I a, ∀ u : S,
          fderiv ℝ (gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P)
            0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ a
              (s.spinConnection.curvatureTensor a X Y (e.symmL ℝ a u)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a U hU W hW haW R hR₀ hR hpar
  let e := s.spinorConnectionChart a
  let f := riemannianExp I M a
  have hf₀ : f 0 = a := riemannianExp_zero a
  have he : a ∈ e.baseSet := s.smoothFrameLiftCover.mem_cover a
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I a) I ∞ f 0 :=
    (contMDiffOn_riemannianExp a).contMDiffAt
      ((isOpen_expDomain (I := I) (M := M) a).mem_nhds (hU.subset_expDomain hU.zero_mem))
  let T (y : M) : S →L[ℝ] s.spinorCore.Fiber y :=
    ((R y).restrictScalars ℝ).comp (e.symmL ℝ a)
  have hT (u : S) : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => (⟨y, T y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W := hR (e.symmL ℝ a u)
  have hT₀ : T a = e.symmL ℝ a := by
    ext u
    change R a (e.symmL ℝ a u) = e.symmL ℝ a u
    rw [hR₀]
    rfl
  have hinv : (T (f 0)).IsInvertible := by
    rw [hf₀, hT₀, ← e.symm_continuousLinearEquivAt_eq' (R := ℝ) he]
    exact ContinuousLinearMap.isInvertible_equiv
  have hrad : ∀ᶠ v in 𝓝 (0 : TangentSpace I a), ∀ u : S,
      s.spinConnection (fun y => T y u) (f v)
        (mfderiv 𝓘(ℝ, TangentSpace I a) I f v
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, TangentSpace I a)) v).symm v)) = 0 := by
    filter_upwards [hU.isOpen.mem_nhds hU.zero_mem,
      hf.continuousAt.preimage_mem_nhds (hW.mem_nhds (hf₀.symm ▸ haW))] with v hv hvW
    intro u
    have hg := mgradient_normalPhase_riemannianExp hU hv
    have hp := hpar (f v) hvW (e.symmL ℝ a u)
    rw [hg] at hp
    exact hp
  obtain ⟨P, heq, hP, hPg, hP₀, hjet⟩ := exists_radial_chartFrameEquiv s.spinConnection e hf
    (hf₀.symm ▸ he) hW (hf₀.symm ▸ haW) T hT hinv hrad
  have hPi : P 0 = ContinuousLinearEquiv.refl ℝ S := by
    apply ContinuousLinearEquiv.ext
    funext u
    have h := congrArg (fun L : S →L[ℝ] S => L u) heq.self_of_nhds
    change P 0 u = e.continuousLinearMapAt ℝ (f 0) (T (f 0) u) at h
    rw [hf₀, hT₀, e.continuousLinearMapAt_symmL he] at h
    exact h
  refine ⟨P, heq, hP, hPi, hPg, hP₀, ?_⟩
  intro X Y u
  have hdf (Z : TangentSpace I a) : mfderiv 𝓘(ℝ, TangentSpace I a) I f 0
      ((tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, TangentSpace I a)) 0).symm Z) = Z := by
    exact mfderiv_riemannianExp_apply_zero a Z
  have hj := hjet X Y u
  rw [hPi, hdf X, hdf Y, hf₀, hT₀] at hj
  rw [riemannOp_eq_curvatureTensor] at hj
  exact hj

end Smoothability.TangentSpinLift
