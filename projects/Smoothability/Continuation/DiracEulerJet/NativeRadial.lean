import Continuation.DiracEulerJet.RadialEquation
import Continuation.DiracOffcenterSource.NativeSource

/-! The original spinor transport equation for its exact complex coefficient germ. -/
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
private abbrev spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] spinorNorm
private abbrev spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] spinorSpace
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

private abbrev spinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
attribute [local instance] spinorComplexSpace
private local instance spinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance


/-- A pointwise transport equation for the original spinor family is the Euler equation
of its exact complex coefficient germ in the same radial gauge. -/
theorem spinor_coefficients_radial_equation :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ (v : TangentSpace I p), v ∈ U →
    riemannianExp I M p v ∈ s.smoothFrameLiftCover.cover p →
    ∀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
          (riemannianExp I M p v)) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) v →
    let e := s.spinorConnectionChart p
    let f := riemannianExp I M p
    gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v v = 0 →
    ∀ C : TangentSpace I p → S →L[ℂ] S, DifferentiableAt ℝ C v →
      (∀ᶠ w in 𝓝 v, (C w).restrictScalars ℝ = (P w).symm.toContinuousLinearMap.comp
        ((e.continuousLinearMapAt ℝ (f w)).comp
          (((B (f w)).restrictScalars ℝ).comp (e.symmL ℝ p)))) →
    ∀ T : S →L[ℂ] S,
      (∀ u : S, T u = (P v).symm
        (e.continuousLinearMapAt ℝ (f v) (F (f v) (e.symmL ℝ p u)))) →
    ∀ a : ℝ,
      (∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun y => B y u) (f v)
          (mgradient I (Smoothability.normalPhase p U) (f v)) + a • B (f v) u = F (f v) u) →
      fderiv ℝ C v v + a • C v = T := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU v hv he B F hB P hP hrad C hC hcoord T hT a htransport
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  apply ContinuousLinearMap.ext
  intro u
  let ev : (S →L[ℂ] S) →L[ℝ] S := (ContinuousLinearMap.apply ℂ S u).restrictScalars ℝ
  have hd : fderiv ℝ (fun w => C w u) v = ev.comp (fderiv ℝ C v) :=
    (ev.hasFDerivAt.comp v hC.hasFDerivAt).fderiv
  have hg : (fun w => C w u) =ᶠ[𝓝 v]
      fun w => (P w).symm
        (e.continuousLinearMapAt ℝ (f w) (B (f w) (e.symmL ℝ p u))) := by
    filter_upwards [hcoord] with w hw
    exact congrArg (fun L : S →L[ℝ] S => L u) hw
  have h := normalChartGauge_radial_equation s.spinConnection e hU hv
    (hB (e.symmL ℝ p u)) he P hP hrad a (F (f v) (e.symmL ℝ p u))
    (htransport (e.symmL ℝ p u))
  change fderiv ℝ _ v v + a • _ = _ at h
  rw [← hg.fderiv_eq, hd, ← hg.self_of_nhds, ← hT u] at h
  exact h

end Smoothability.TangentSpinLift
