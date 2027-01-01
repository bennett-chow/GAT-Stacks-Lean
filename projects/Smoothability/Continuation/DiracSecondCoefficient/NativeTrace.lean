import Continuation.DiracSecondCoefficient.NormalFixedTrace
import Continuation.DiracSecondCoefficient.ConnectionSecondDerivative
import Continuation.DiracSecondCoefficient.LinearSecondDerivative
import Continuation.DiracEulerJet.NativeRadial

/-! The original raw Laplacian in the exact complex coefficient germ. -/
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


/-- In the supplied actual normal radial gauge, the original raw Laplacian is
exactly the fixed-frame trace of the second derivative of its complex coefficient germ.
The connection first jet is the original half-curvature tensor. -/
theorem spinor_coefficients_rawLaplacian_normal_center :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ (c : s.SmoothFrameLiftCover) (a : M), p ∈ c.cover a →
    ∀ B : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ 2 (fun y => (P y).toContinuousLinearMap) 0 →
    let e := s.spinorConnectionChart p
    let f := riemannianExp I M p
    let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
    A 0 = 0 →
      (∀ X Y : TangentSpace I p, ∀ u : S,
        fderiv ℝ A 0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ p
          (s.spinConnection.curvatureTensor p X Y (e.symmL ℝ p u))) →
    ∀ C : TangentSpace I p → S →L[ℂ] S, ContDiffAt ℝ 2 C 0 →
      (∀ᶠ v in 𝓝 0, (C v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
        ((e.continuousLinearMapAt ℝ (f v)).comp
          (((B (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) →
    ∀ u : S,
      (P 0).symm (e.continuousLinearMapAt ℝ p
        (rawBundleConnLap s.metric s.spinConnection (fun y => B y (e.symmL ℝ p u)) p)) =
          ∑ i : Fin 4, fderiv ℝ (fderiv ℝ C) 0 (c.frameColumn a i p)
            (c.frameColumn a i p) u := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU c a hp B hB P hP hA0 hjet C hC hcoord u
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
  let q := fun v => (P v).symm (e.continuousLinearMapAt ℝ (f v) (B (f v) (e.symmL ℝ p u)))
  have hzero : A 0 = 0 := hA0
  have he : p ∈ e.baseSet := s.smoothFrameLiftCover.mem_cover p
  have hf0 : f 0 = p := riemannianExp_zero p
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    contMDiffAt_riemannianExp (hU.subset_expDomain hU.zero_mem)
  have hAd : DifferentiableAt ℝ A 0 :=
    differentiableAt_gaugeTransformConnectionForm
      ((contDiffAt_chartConnectionForm s.spinConnection s.spinConnection_contMDiff e hf
        (hf0.symm ▸ he)).differentiableAt (by simp)) hP
  let ev : (S →L[ℂ] S) →L[ℝ] S := (ContinuousLinearMap.apply ℂ S u).restrictScalars ℝ
  have hCu : ContDiffAt ℝ 2 (fun v => C v u) 0 := ev.contDiff.contDiffAt.comp 0 hC
  have hq : q =ᶠ[𝓝 0] fun v => C v u := by
    filter_upwards [hcoord] with v hv
    exact (congrArg (fun L : S →L[ℝ] S => L u) hv).symm
  have hqs : ContDiffAt ℝ 2 q 0 := hCu.congr_of_eventuallyEq hq
  have hqd : fderiv ℝ q =ᶠ[𝓝 0] fderiv ℝ (fun v => C v u) := hq.fderiv
  have htrace := SpinSpinCCompatibility.spinor_rawLaplacian_eq_gauge_normal_fixed_frame_trace
    s p hU c a hp e he (fun y => B y (e.symmL ℝ p u)) (hB (e.symmL ℝ p u)) P
      (hP.of_le (by norm_num))
  rw [htrace]
  apply Finset.sum_congr rfl
  intro i _
  let X := c.frameColumn a i p
  have hj : fderiv ℝ A 0 X X (q 0) = 0 := by
    simpa only [s.spinConnection.curvatureTensor_self, LinearMap.zero_apply,
      map_zero, smul_zero] using hjet X X (q 0)
  change connectionFormCovDeriv A (connectionFormCovDeriv A q X) X 0 = _
  rw [connectionFormCovDeriv_twice hAd hqs, hzero, hj]
  simp only [zero_apply, add_zero]
  rw [hqd.fderiv_eq]
  exact ev.fderiv_fderiv_comp_of_contDiffAt hC X X

end Smoothability.TangentSpinLift
