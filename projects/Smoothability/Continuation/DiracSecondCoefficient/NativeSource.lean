import Continuation.DiracSecondCoefficient.NativeTrace
import Continuation.DiracGaugeTrace.NativeTrace

/-! The original source trace at the normal center, with its scalar potential. -/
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


open PositiveCliffordQuaternionic

/-- The complete original source at the center is the trace of the coefficient's
ordinary Hessian, minus the original scalar-curvature potential. The coefficient
need not be scalar, and its value need not vanish. -/
theorem spinor_source_chirality_trace_normal_center :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ (c : s.SmoothFrameLiftCover) (a : M), p ∈ c.cover a →
    ∀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
      (∀ u : s.spinorCore.Fiber p, F p u =
        rawBundleConnLap s.metric s.spinConnection (fun y => B y u) p -
          s.spinCurvatureEndomorphism p (B p u)) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ 2 (fun y => (P y).toContinuousLinearMap) 0 →
      P 0 = ContinuousLinearEquiv.refl ℝ S →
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
    let φ := fun v => Matrix.trace (chirality * LinearMap.toMatrix' (C v).toLinearMap)
    LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (F p).toLinearMap) =
        (∑ i : Fin 4, fderiv ℝ (fun v => fderiv ℝ φ v (c.frameColumn a i p)) 0
          (c.frameColumn a i p)) - (s.metric.scalarCurvature p / 4) • φ 0 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU c a hp B F hB hF P hP hP0 hA0 hjet C hC hcoord
  let e := s.spinorConnectionChart p
  have he : p ∈ e.baseSet := s.smoothFrameLiftCover.mem_cover p
  let e0 := e.continuousLinearEquivAt ℂ p he
  let T := e0.toContinuousLinearMap.comp ((F p).comp e0.symm.toContinuousLinearMap)
  let k := s.metric.scalarCurvature p / 4
  let X := fun i => c.frameColumn a i p
  have hf0 : riemannianExp I M p 0 = p := riemannianExp_zero p
  have he0 (u : S) : e0.symm u = e.symmL ℝ p u := (e.symmL_apply he u).symm
  have he1 (u : s.spinorCore.Fiber p) : e0 u = e.continuousLinearMapAt ℝ p u :=
    (e.continuousLinearMapAt_apply_of_mem ℝ he u).symm
  have hC0 (u : S) : C 0 u = e.continuousLinearMapAt ℝ p (B p (e.symmL ℝ p u)) := by
    have h := congrArg (fun L : S →L[ℝ] S => L u) hcoord.self_of_nhds
    change C 0 u = (P 0).symm (e.continuousLinearMapAt ℝ (riemannianExp I M p 0)
      (B (riemannianExp I M p 0) (e.symmL ℝ p u))) at h
    have h' : C 0 u = e.continuousLinearMapAt ℝ (riemannianExp I M p 0)
        (B (riemannianExp I M p 0) (e.symmL ℝ p u)) := by
      simpa only [hP0, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply] using h
    exact h'.trans (congrArg
      (fun y : M => e.continuousLinearMapAt ℝ y (B y (e.symmL ℝ p u))) hf0)
  have hT : T = (∑ i : Fin 4, fderiv ℝ (fderiv ℝ C) 0 (X i) (X i)) - k • C 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have ht : T u = e.continuousLinearMapAt ℝ p (F p (e.symmL ℝ p u)) := by
      change e0 (F p (e0.symm u)) = _
      rw [he0, he1]
    rw [ht, hF, map_sub]
    change _ = (∑ i : Fin 4, fderiv ℝ (fderiv ℝ C) 0 (X i) (X i)) u - k • C 0 u
    rw [sum_apply]
    apply congrArg₂ (· - ·)
    · have hlap := s.spinor_coefficients_rawLaplacian_normal_center p hU c a hp
        B hB P hP hA0 hjet C hC hcoord u
      simpa only [hP0, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]
        using hlap
    · rw [s.spinCurvatureEndomorphism_eq_scalarCurvature]
      change e.continuousLinearMapAt ℝ p (k • B p (e.symmL ℝ p u)) = k • C 0 u
      rw [map_smul, hC0]
  let Γ : S →L[ℂ] S := (Matrix.toLin' chirality).toContinuousLinearMap
  let ℓ : (S →L[ℂ] S) →L[ℝ] ℂ :=
    ((TauCeti.traceCLM ℂ S).comp (ContinuousLinearMap.compL ℂ S S S Γ)).restrictScalars ℝ
  have hℓ (L : S →L[ℂ] S) :
      ℓ L = Matrix.trace (chirality * LinearMap.toMatrix' L.toLinearMap) := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp L.toLinearMap) = _
    rw [← Matrix.toLin'_toMatrix' L.toLinearMap, ← Matrix.toLin'_mul,
      Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
  have hn : LinearMap.trace ℂ (s.spinorCore.Fiber p)
      ((Matrix.toLin' chirality).comp (F p).toLinearMap) = ℓ T :=
    s.spinor_chirality_trace_gauge p p he (ContinuousLinearEquiv.refl ℂ S) (fun _ => rfl) (F p)
  let φ := fun v => ℓ (C v)
  have hφ : ContDiffAt ℝ 2 φ 0 := ℓ.contDiff.contDiffAt.comp 0 hC
  have hφd : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdir (Z : TangentSpace I p) :
      fderiv ℝ (fun v => fderiv ℝ φ v Z) 0 Z = ℓ (fderiv ℝ (fderiv ℝ C) 0 Z Z) := by
    have hd := congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L Z)
      (hφd.hasFDerivAt.clm_apply (hasFDerivAt_const Z 0)).fderiv
    have hd' : fderiv ℝ (fun v => fderiv ℝ φ v Z) 0 Z = fderiv ℝ (fderiv ℝ φ) 0 Z Z := by
      simpa only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
        ContinuousLinearMap.flip_apply] using hd
    exact hd'.trans (ℓ.fderiv_fderiv_comp_of_contDiffAt hC Z Z)
  simp only [← hℓ]
  rw [hn, hT, map_sub, map_sum, map_smul]
  change (∑ i : Fin 4, ℓ (fderiv ℝ (fderiv ℝ C) 0 (X i) (X i))) - k • ℓ (C 0) =
    (∑ i : Fin 4, fderiv ℝ (fun v => fderiv ℝ (fun w => ℓ (C w)) v (X i)) 0 (X i)) -
      k • ℓ (C 0)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (hdir (X i)).symm

end Smoothability.TangentSpinLift
