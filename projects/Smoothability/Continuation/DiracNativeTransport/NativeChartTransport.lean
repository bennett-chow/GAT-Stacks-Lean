import Continuation.DiracChartTransport.SpinorChartFundamental

/-! # Complex transport between the original spinor fibers in one chart

The actual native fundamental family gives complex continuous-linear maps between
initial and current original fibers. All transport laws are confined to the given
chart-contained curve family and its original finite open time interval.
-/

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

section ScalarUpgrade

variable {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
  [Module ℝ V] [Module ℝ W] [Module ℂ V] [Module ℂ W]
  [TopologicalSpace V] [TopologicalSpace W]

private def complexLinearMapOfReal (f : V →L[ℝ] W)
    (hf : ∀ (z : ℂ) (v : V), f (z • v) = z • f v) : V →L[ℂ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := hf
  cont := f.continuous

private theorem complexLinearMapOfReal_isInvertible (f : V →L[ℝ] W)
    (hf : ∀ (z : ℂ) (v : V), f (z • v) = z • f v) (h : f.IsInvertible) :
    (complexLinearMapOfReal f hf).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_isHomeomorph
  change IsHomeomorph (f : V → W)
  exact h.isHomeomorph

end ScalarUpgrade

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance nativeTransportSpinorAdd (x : M) :
    IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance nativeTransportSpinorRealSMul (x : M) :
    ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance nativeTransportSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance nativeTransportSpinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance nativeTransportSpinorSmooth :
    ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance nativeTransportSpinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
private local instance nativeTransportSpinorComplexSMul (x : M) :
    ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance nativeTransportSpinorComplexVector :
    VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle

private theorem spinorConnectionChart_complex_smul (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (z : ℂ) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (z • w) =
      z • (s.spinorConnectionChart a).continuousLinearMapAt ℝ x w := by
  let e := s.spinorConnectionChart a
  have h (u : s.spinorCore.Fiber x) :
      e.continuousLinearMapAt ℝ x u = e.continuousLinearMapAt ℂ x u := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) e hx]
  exact (h (z • w)).trans (((e.continuousLinearMapAt ℂ x).map_smul z w).trans
    (congrArg (fun t : S => z • t) (h w).symm))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [T2Space M]

/-- A curve family contained in one original spinor chart has complex continuous-linear
transport between its original fibers. The maps start at the identity, are invertible,
preserve the original Hermitian pairing, and give smooth parallel time fields. Their
action is jointly smooth in parameters, time and initial original-chart coordinates. -/
theorem exists_contMDiffOn_spinor_chart_transport (a : M)
    {U : Set P} (hU : IsOpen U) {α β t₀ : ℝ} (ht₀ : t₀ ∈ Ioo α β)
    {γ : P → ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (uncurry γ) (U ×ˢ Ioo α β))
    (he : MapsTo (uncurry γ) (U ×ˢ Ioo α β) (s.smoothFrameLiftCover.cover a)) :
    ∃ T : ∀ (p : P) (t : ℝ),
        s.spinorCore.Fiber (γ p t₀) →L[ℂ] s.spinorCore.Fiber (γ p t),
      (∀ p ∈ U, T p t₀ = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber (γ p t₀))) ∧
      (∀ p ∈ U, ∀ t ∈ Ioo α β, (T p t).IsInvertible) ∧
      (∀ p ∈ U, ∀ w : s.spinorCore.Fiber (γ p t₀),
        ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S)) ∞
          (fun t => (⟨γ p t, T p t w⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (Ioo α β)) ∧
      (∀ p ∈ U, ∀ w : s.spinorCore.Fiber (γ p t₀), ∀ t ∈ Ioo α β,
        s.spinConnection.derivAlongWithin (γ p) (fun r => T p r w) (Ioo α β) t = 0) ∧
      (∀ p ∈ U, ∀ v w : s.spinorCore.Fiber (γ p t₀), ∀ t ∈ Ioo α β,
        s.spinorHermitianFiber (γ p t) (T p t v) (T p t w) =
          s.spinorHermitianFiber (γ p t₀) v w) ∧
      ContMDiffOn 𝓘(ℝ, (P × ℝ) × S) (I.prod 𝓘(ℝ, S)) ∞
        (fun q => (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2
          ((s.spinorConnectionChart a).symmL ℝ (γ q.1.1 t₀) q.2)⟩ :
            Bundle.TotalSpace S s.spinorCore.Fiber)) ((U ×ˢ Ioo α β) ×ˢ univ) := by
  classical
  obtain ⟨Φ, -, hΦ₀, hinv, -, hlift, hpar, hpair, hcomplex⟩ :=
    s.exists_contDiffOn_spinor_chart_parallel_fundamental a hU ht₀ hγ he
  let e := s.spinorConnectionChart a
  have hbase (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ioo α β) :
      γ p t ∈ e.baseSet :=
    he (show (p, t) ∈ U ×ˢ Ioo α β from ⟨hp, ht⟩)
  let A (p : P) (t : ℝ) :
      s.spinorCore.Fiber (γ p t₀) →L[ℝ] s.spinorCore.Fiber (γ p t) :=
    (e.symmL ℝ (γ p t)).comp ((Φ p t).comp (e.continuousLinearMapAt ℝ (γ p t₀)))
  have hAcomplex (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ioo α β)
      (z : ℂ) (w : s.spinorCore.Fiber (γ p t₀)) :
      A p t (z • w) = z • A p t w := by
    change e.symmL ℝ (γ p t) (Φ p t (e.continuousLinearMapAt ℝ (γ p t₀) (z • w))) =
      z • e.symmL ℝ (γ p t) (Φ p t (e.continuousLinearMapAt ℝ (γ p t₀) w))
    rw [s.spinorConnectionChart_complex_smul a (γ p t₀) (hbase p hp t₀ ht₀) z w]
    exact hcomplex p hp z (e.continuousLinearMapAt ℝ (γ p t₀) w) t ht
  let T : ∀ (p : P) (t : ℝ),
      s.spinorCore.Fiber (γ p t₀) →L[ℂ] s.spinorCore.Fiber (γ p t) := fun p t =>
    if h : p ∈ U ∧ t ∈ Ioo α β then
      complexLinearMapOfReal (A p t) (hAcomplex p h.1 t h.2)
    else 0
  have hTmap (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ioo α β) :
      T p t = complexLinearMapOfReal (A p t) (hAcomplex p hp t ht) := by
    dsimp only [T]
    rw [dite_eq_left ⟨hp, ht⟩]
  have hT (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ioo α β)
      (w : s.spinorCore.Fiber (γ p t₀)) :
      T p t w = e.symmL ℝ (γ p t) (Φ p t (e.continuousLinearMapAt ℝ (γ p t₀) w)) := by
    rw [hTmap p hp t ht]
    rfl
  have hTcoord (p : P) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Ioo α β) (v : S) :
      T p t (e.symmL ℝ (γ p t₀) v) = e.symmL ℝ (γ p t) (Φ p t v) := by
    rw [hT p hp t ht, e.continuousLinearMapAt_symmL (hbase p hp t₀ ht₀)]
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply ContinuousLinearMap.ext
    intro w
    rw [hT p hp t₀ ht₀ w, hΦ₀ p hp]
    exact e.symmL_continuousLinearMapAt (hbase p hp t₀ ht₀) w
  · intro p hp t ht
    rw [hTmap p hp t ht]
    apply complexLinearMapOfReal_isInvertible
    have hstart : (e.continuousLinearMapAt ℝ (γ p t₀)).IsInvertible := by
      exact ⟨e.continuousLinearEquivAt ℝ (γ p t₀) (hbase p hp t₀ ht₀),
        e.coe_continuousLinearEquivAt_eq' (hbase p hp t₀ ht₀)⟩
    have hend : (e.symmL ℝ (γ p t)).IsInvertible := by
      exact ⟨(e.continuousLinearEquivAt ℝ (γ p t) (hbase p hp t ht)).symm,
        e.symm_continuousLinearEquivAt_eq' (hbase p hp t ht)⟩
    exact hend.comp ((hinv p hp t ht).comp hstart)
  · intro p hp w
    have hpath : ContDiff ℝ ∞
        (fun r : ℝ => ((p, r), e.continuousLinearMapAt ℝ (γ p t₀) w)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    apply (hlift.comp hpath.contMDiff.contMDiffOn
      (fun r hr => ⟨⟨hp, hr⟩, mem_univ _⟩)).congr
    intro t ht
    exact congrArg (fun z : s.spinorCore.Fiber (γ p t) =>
      (⟨γ p t, z⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (hT p hp t ht w)
  · intro p hp w t ht
    exact (s.spinConnection.derivAlongWithin_congr
      (fun r hr => hT p hp r hr w) (hT p hp t ht w)).trans
        (hpar p hp (e.continuousLinearMapAt ℝ (γ p t₀) w) t ht)
  · intro p hp v w t ht
    rw [hT p hp t ht v, hT p hp t ht w]
    calc
      s.spinorHermitianFiber (γ p t)
          (e.symmL ℝ (γ p t) (Φ p t (e.continuousLinearMapAt ℝ (γ p t₀) v)))
          (e.symmL ℝ (γ p t) (Φ p t (e.continuousLinearMapAt ℝ (γ p t₀) w))) =
          spinorHermitian (e.continuousLinearMapAt ℝ (γ p t₀) v)
            (e.continuousLinearMapAt ℝ (γ p t₀) w) :=
        hpair p hp _ _ t ht
      _ = s.spinorHermitianFiber (γ p t₀) v w := by
        rw [e.continuousLinearMapAt_apply_of_mem ℝ (hbase p hp t₀ ht₀),
          e.continuousLinearMapAt_apply_of_mem ℝ (hbase p hp t₀ ht₀)]
        exact s.spinorHermitianFiber_connectionChart a (γ p t₀) (hbase p hp t₀ ht₀) v w
  · apply hlift.congr
    rintro ⟨⟨p, t⟩, v⟩ hq
    exact congrArg (fun z : s.spinorCore.Fiber (γ p t) =>
      (⟨γ p t, z⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
        (hTcoord p hq.1.1 t hq.1.2 v)

end Smoothability.TangentSpinLift
