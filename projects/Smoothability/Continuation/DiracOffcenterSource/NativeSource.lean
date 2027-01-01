import Continuation.DiracOffcenterSource.ScalarDerivative
import Continuation.DiracFixedFrame.All
import Continuation.DiracCurvatureContraction.NativeScalar
import Continuation.DiracGaugeTrace.GradedSource

/-! The complete original off-center Dirac source in a scalar germ gauge. -/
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

/-- The complete original source of a scalar coefficient germ has precisely the
quadratic connection chirality trace in the same actual complex frame. The original
Levi-Civita correction and scalar curvature potential are included and canceled by trace. -/
theorem spinor_scalar_germ_source_chirality_trace :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ (v : TangentSpace I p), v ∈ U →
    ∀ hv : riemannianExp I M p v ∈ s.smoothFrameLiftCover.cover p,
    ∀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (riemannianExp I M p v)) →
      (∀ u : s.spinorCore.Fiber p, F (riemannianExp I M p v) u =
        rawBundleConnLap s.metric s.spinConnection (fun y => B y u) (riemannianExp I M p v) -
          s.spinCurvatureEndomorphism (riemannianExp I M p v) (B (riemannianExp I M p v) u)) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ 1 (fun y => (P y).toContinuousLinearMap) v →
    ∀ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
      DifferentiableAt ℝ D v →
    ∀ q : TangentSpace I p → ℝ, ContDiffAt ℝ 2 q v →
    let e := s.spinorConnectionChart p
    let f := riemannianExp I M p
    let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
    (∀ᶠ w in 𝓝 v, ∀ X : TangentSpace I p, (D w X).restrictScalars ℝ = A w X) →
    (∀ u : S, (fun w => (P w).symm
      (e.continuousLinearMapAt ℝ (f w) (B (f w) (e.symmL ℝ p u)))) =ᶠ[𝓝 v]
        (fun w => q w • u)) →
    (∀ᶠ w in 𝓝 v, ∀ X : TangentSpace I p,
      Matrix.trace (chirality * LinearMap.toMatrix' (D w X).toLinearMap) = 0) →
    ∀ Q : S ≃L[ℂ] S, Q.restrictScalars ℝ = P v →
    let e₀ := e.continuousLinearEquivAt ℂ p (s.smoothFrameLiftCover.mem_cover p)
    let eᵥ := e.continuousLinearEquivAt ℂ (f v) hv
    let T := Q.symm.toContinuousLinearMap.comp
      (eᵥ.toContinuousLinearMap.comp ((F (f v)).comp e₀.symm.toContinuousLinearMap))
    let Y := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f
      (s.smoothFrameLiftCover.frameColumn p i) w
    Matrix.trace (chirality * LinearMap.toMatrix' T.toLinearMap) =
      q v • ∑ i : Fin 4, Matrix.trace (chirality * LinearMap.toMatrix'
        ((D v (Y i v)).comp (D v (Y i v))).toLinearMap) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU v hv hcover B F hB hF P hP D hD q hq hreal hscalar htrace Q hQ
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
  let e₀ := e.continuousLinearEquivAt ℂ p (s.smoothFrameLiftCover.mem_cover p)
  let eᵥ := e.continuousLinearEquivAt ℂ (f v) hcover
  let T := Q.symm.toContinuousLinearMap.comp
    (eᵥ.toContinuousLinearMap.comp ((F (f v)).comp e₀.symm.toContinuousLinearMap))
  let b := fun u w => (P w).symm
    (e.continuousLinearMapAt ℝ (f w) (B (f w) (e.symmL ℝ p u)))
  let Z := fun i => s.smoothFrameLiftCover.frameColumn p i
  let Y : Fin 4 → TangentSpace I p → TangentSpace I p :=
    fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f (Z i) w
  let C := fun i => (mfderiv 𝓘(ℝ, TangentSpace I p) I f v).inverse
    (s.tangentMetricConnection (Z i) (f v) (Z i (f v)))
  let k := s.metric.scalarCurvature (f v) / 4
  have hQi (u : S) : Q.symm u = (P v).symm u := by
    have ha (w : S) : Q w = P v w := congrArg (fun L : S ≃L[ℝ] S => L w) hQ
    apply Q.injective
    rw [Q.apply_symm_apply, ha, (P v).apply_symm_apply]
  have he₀ (u : S) : e₀.symm u = e.symmL ℝ p u :=
    (e.symmL_apply (s.smoothFrameLiftCover.mem_cover p) u).symm
  have heᵥ (u : s.spinorCore.Fiber (f v)) : eᵥ u = e.continuousLinearMapAt ℝ (f v) u :=
    (e.continuousLinearMapAt_apply_of_mem ℝ hcover u).symm
  have hT (u : S) : T u =
      (∑ i : Fin 4, (connectionFormCovDeriv A
        (fun w => connectionFormCovDeriv A (b u) (Y i w) w) (Y i v) v -
          connectionFormCovDeriv A (b u) (C i) v)) - k • b u v := by
    have ht : T u = (P v).symm
        (e.continuousLinearMapAt ℝ (f v) (F (f v) (e.symmL ℝ p u))) := by
      change Q.symm (eᵥ (F (f v) (e₀.symm u))) = _
      exact (hQi _).trans (congrArg (P v).symm
        ((heᵥ _).trans (congrArg (fun w => e.continuousLinearMapAt ℝ (f v) (F (f v) w))
          (he₀ u))))
    rw [ht, hF, map_sub, map_sub]
    have hlap := SpinSpinCCompatibility.spinor_rawLaplacian_eq_gauge_fixed_trace s p hU v hv
      s.smoothFrameLiftCover p hcover e hcover (fun y => B y (e.symmL ℝ p u))
      (hB (e.symmL ℝ p u)) P hP
    apply congrArg₂ (· - ·) hlap
    rw [s.spinCurvatureEndomorphism_eq_scalarCurvature]
    change (P v).symm (e.continuousLinearMapAt ℝ (f v) (k • B (f v) (e.symmL ℝ p u))) = _
    rw [map_smul, map_smul]
  have hY (i : Fin 4) : DifferentiableAt ℝ (Y i) v := by
    have hZ : ContMDiffAt I I.tangent 1 (T% (Z i)) (f v) :=
      ((s.smoothFrameLiftCover.contMDiffOn_frameColumn p i).contMDiffAt
        ((s.smoothFrameLiftCover.cover p).isOpen.mem_nhds hcover)).of_le (by simp)
    exact (hU.contDiffAt_mpullback_riemannianExp hv hZ).differentiableAt (by norm_num)
  let Γ : S →L[ℂ] S := (Matrix.toLin' chirality).toContinuousLinearMap
  let ℓ : (S →L[ℂ] S) →L[ℝ] ℂ :=
    ((TauCeti.traceCLM ℂ S).comp (ContinuousLinearMap.compL ℂ S S S Γ)).restrictScalars ℝ
  have hℓ (L : S →L[ℂ] S) :
      ℓ L = Matrix.trace (chirality * LinearMap.toMatrix' L.toLinearMap) := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp L.toLinearMap) = _
    rw [← Matrix.toLin'_toMatrix' L.toLinearMap, ← Matrix.toLin'_mul,
      Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
  have hid : ℓ (ContinuousLinearMap.id ℂ S) = 0 := by
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp (LinearMap.id)) = 0
    rw [LinearMap.comp_id, Matrix.trace_toLin'_eq, trace_chirality]
  have htr : ∀ᶠ w in 𝓝 v, ∀ X : TangentSpace I p, ℓ (D w X) = 0 :=
    htrace.mono fun w hw X => (hℓ (D w X)).trans (hw X)
  simpa only [hℓ] using
    trace_scalar_germ_connection_operator ℓ hid hq hD hY hscalar hreal htr C k T hT

/-- Near the center, finite regularity and the original scalar coefficient germ give
the complete source trace identity in every actual complex frame restricting to the same gauge. -/
theorem spinor_scalar_germ_source_chirality_trace_eventually :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p, F y u =
        rawBundleConnLap s.metric s.spinConnection (fun z => B z u) y -
          s.spinCurvatureEndomorphism y (B y u)) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ 1 (fun y => (P y).toContinuousLinearMap) 0 →
    ∀ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
      ContDiffAt ℝ 1 D 0 →
    ∀ q : TangentSpace I p → ℝ, ContDiffAt ℝ 2 q 0 →
    let e := s.spinorConnectionChart p
    let f := riemannianExp I M p
    let A := gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
      (D v X).restrictScalars ℝ = A v X) →
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p,
      Matrix.trace (chirality * LinearMap.toMatrix' (D v X).toLinearMap) = 0) →
    (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ u : S,
      (P v).symm (e.continuousLinearMapAt ℝ (f v) (B (f v) (e.symmL ℝ p u))) = q v • u) →
  let Y := fun i w => VectorField.mpullback 𝓘(ℝ, TangentSpace I p) I f
    (s.smoothFrameLiftCover.frameColumn p i) w
  ∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∃ hv : f v ∈ s.smoothFrameLiftCover.cover p,
    ∀ Q : S ≃L[ℂ] S, Q.restrictScalars ℝ = P v →
    let e₀ := e.continuousLinearEquivAt ℂ p (s.smoothFrameLiftCover.mem_cover p)
    let eᵥ := e.continuousLinearEquivAt ℂ (f v) hv
    let T := Q.symm.toContinuousLinearMap.comp
      (eᵥ.toContinuousLinearMap.comp ((F (f v)).comp e₀.symm.toContinuousLinearMap))
    Matrix.trace (chirality * LinearMap.toMatrix' T.toLinearMap) =
      q v • ∑ i : Fin 4, Matrix.trace (chirality * LinearMap.toMatrix'
        ((D v (Y i v)).comp (D v (Y i v))).toLinearMap) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW B F hB hF P hP D hD q hq hreal htrace hscalar
  let f := riemannianExp I M p
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    contMDiffAt_riemannianExp (hU.subset_expDomain hU.zero_mem)
  have hf₀ : f 0 = p := riemannianExp_zero p
  have hcover : ∀ᶠ v in 𝓝 (0 : TangentSpace I p),
      f v ∈ s.smoothFrameLiftCover.cover p :=
    hf.continuousAt.preimage_mem_nhds
      ((s.smoothFrameLiftCover.cover p).isOpen.mem_nhds
        (hf₀.symm ▸ s.smoothFrameLiftCover.mem_cover p))
  have hWnear : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), f v ∈ W :=
    hf.continuousAt.preimage_mem_nhds (hW.mem_nhds (hf₀.symm ▸ hpW))
  have hP₁ : ContDiffAt ℝ 1 (fun v => (P v).toContinuousLinearMap) 0 := hP
  have hD₁ : ContDiffAt ℝ 1 D 0 := hD
  have hdom : ∀ᶠ v in 𝓝 (0 : TangentSpace I p), v ∈ U :=
    hU.isOpen.mem_nhds hU.zero_mem
  have hdata := hdom.and (hcover.and (hWnear.and
    ((hP₁.eventually (by norm_num)).and ((hD₁.eventually (by norm_num)).and
      ((hq.eventually (by norm_num)).and (hreal.eventually_nhds.and
        (htrace.eventually_nhds.and hscalar.eventually_nhds)))))))
  filter_upwards [hdata] with v hv
  obtain ⟨hv, hcv, hw, hPv, hDv, hqv, hrv, htv, hsv⟩ := hv
  refine ⟨hcv, ?_⟩
  intro Q hQ
  have hs := s.spinor_scalar_germ_source_chirality_trace p hU v hv hcv B F
    (fun u => (hB u).contMDiffAt (hW.mem_nhds hw))
    (by
      intro u
      have hu := hF (f v) hw u
      dsimp +instances only [spinorNorm, spinorSpace, spinorComplexSpace] at hu ⊢
      convert (sameFun := false) hu) P hPv D (hDv.differentiableAt (by norm_num)) q hqv hrv
    (fun u => hsv.mono fun w hwu => hwu u) htv Q hQ
  convert (sameFun := false) hs

end Smoothability.TangentSpinLift
