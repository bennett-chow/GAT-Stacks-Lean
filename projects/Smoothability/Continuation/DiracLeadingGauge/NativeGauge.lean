import Continuation.DiracNativeRadialGauge.NativeRadial
import Continuation.DiracRadialGaugeSymmetry.NativeTrace
import Continuation.DiracNativeRadialGauge.CurvatureComparison
import Continuation.DiracRadialEquation.EndpointTransport
import Smoothability.Topology.TangentSpinConnectionRegularity

/-! The original leading coefficient in the same native curvature gauge. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open Smoothability.PositiveCliffordQuaternionic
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

/-- The leading coefficient is scalar in the very same original parallel frame whose
connection has radial vanishing, the original half-curvature first jet, and both trace
cancellations. The scalar is the reciprocal square root of the supplied native density. -/
theorem exists_leading_spinor_curvature_gauge :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) {U : Set (TangentSpace I a)}, IsNormalDomain I M a U →
    ∀ {W : Set M}, IsOpen W → a ∈ W →
    ∀ R : ∀ y, s.spinorCore.Fiber a →L[ℂ] s.spinorCore.Fiber y,
      R a = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber a) →
      (∀ u : s.spinorCore.Fiber a, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber a,
        s.spinConnection (fun z => R z u) y (mgradient I (normalPhase a U) y) = 0) →
      (∀ y ∈ W, ∀ u v : s.spinorCore.Fiber a,
        s.spinorHermitianFiber y (R y u) (R y v) = s.spinorHermitianFiber a u v) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber a,
        R y (s.spinorQuaternionicFiber a u) = s.spinorQuaternionicFiber y (R y u)) →
    ∀ (J : M → ℝ) (B : ∀ y, s.spinorCore.Fiber a →L[ℂ] s.spinorCore.Fiber y),
      (∀ᶠ y in 𝓝 a, B y = (Real.sqrt (J y))⁻¹ • R y) →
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
        (∀ X Y : TangentSpace I a, ∀ u : S,
          fderiv ℝ (gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P)
            0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ a
              (s.spinConnection.curvatureTensor a X Y (e.symmL ℝ a u))) ∧
        (∀ᶠ v in 𝓝 (0 : TangentSpace I a), ∀ X : TangentSpace I a, ∃ D : S →L[ℂ] S,
          D.restrictScalars ℝ =
            gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v X ∧
          (∀ u, D (quaternionic u) = quaternionic (D u)) ∧
          (∀ u w, spinorHermitian (D u) w + spinorHermitian u (D w) = 0) ∧
          Matrix.trace (LinearMap.toMatrix' D.toLinearMap) = 0 ∧
          Matrix.trace (chirality * LinearMap.toMatrix' D.toLinearMap) = 0) ∧
        ∀ᶠ v in 𝓝 (0 : TangentSpace I a), ∀ u : S,
          (P v).symm (e.continuousLinearMapAt ℝ (f v) (B (f v) (e.symmL ℝ a u))) =
            (Real.sqrt (J (f v)))⁻¹ • u := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a U hU W hW haW R hR₀ hR hpar hherm hQ J B hB
  let e := s.spinorConnectionChart a
  let f := riemannianExp I M a
  obtain ⟨P, hcoord, hP, hP₀, hradial, hzero, hjet⟩ :=
    s.exists_radial_gauge_of_spinor_transport a hU hW haW R hR₀ hR hpar
  have hf₀ : f 0 = a := riemannianExp_zero a
  have hexp : ContinuousAt f 0 :=
    ((contMDiffOn_riemannianExp a).contMDiffAt
      ((isOpen_expDomain (I := I) (M := M) a).mem_nhds
        (hU.subset_expDomain hU.zero_mem))).continuousAt
  have he : f 0 ∈ s.smoothFrameLiftCover.cover a := by
    rw [hf₀]
    exact s.smoothFrameLiftCover.mem_cover a
  have hWa₀ : W ∈ 𝓝 (f 0) := by
    rw [hf₀]
    exact hW.mem_nhds haW
  refine ⟨P, hcoord, hP, hP₀, hradial, hzero, hjet,
    s.spinor_transport_gauge_trace a hexp he hWa₀ R hherm hQ P
      (hP.of_le (by simp)) hcoord, ?_⟩
  have hBf : ∀ᶠ v in 𝓝 (0 : TangentSpace I a),
      B (f v) = (Real.sqrt (J (f v)))⁻¹ • R (f v) := by
    have hB' : ∀ᶠ y in 𝓝 (f 0), B y = (Real.sqrt (J y))⁻¹ • R y := by
      rwa [hf₀]
    exact hexp.eventually hB'
  filter_upwards [hcoord, hBf] with v hv hBv
  intro u
  have hvu := congrArg (fun L : S →L[ℝ] S => L u) hv
  change P v u = e.continuousLinearMapAt ℝ (f v) (R (f v) (e.symmL ℝ a u)) at hvu
  rw [hBv]
  change (P v).symm (e.continuousLinearMapAt ℝ (f v)
    ((Real.sqrt (J (f v)))⁻¹ • R (f v) (e.symmL ℝ a u))) = _
  rw [map_smul, ← hvu, map_smul, ContinuousLinearEquiv.symm_apply_apply]

end Smoothability.TangentSpinLift
