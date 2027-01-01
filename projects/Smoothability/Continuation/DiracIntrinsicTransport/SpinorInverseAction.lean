import Continuation.DiracIntrinsicTransport.InverseAction
import Continuation.DiracNativeTransport.NativeChartTransport

/-! # Smooth canonical inverse action for the original complex spinor maps -/

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth invertible original complex spinor action has a jointly smooth canonical
inverse action in current chart coordinates. Only the original real scalar restriction
is used to apply real manifold calculus; both inverse functions are proved equal. -/
theorem contMDiffOn_spinor_chart_inverse_action (a : M)
    {U : Set P} {J : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J) {γ : P → ℝ → M}
    (he : MapsTo (uncurry γ) (U ×ˢ J) (s.smoothFrameLiftCover.cover a))
    (T : ∀ (p : P) (t : ℝ),
      s.spinorCore.Fiber (γ p t₀) →L[ℂ] s.spinorCore.Fiber (γ p t))
    (hT : ∀ p ∈ U, ∀ t ∈ J, (T p t).IsInvertible)
    (hact : ContMDiffOn 𝓘(ℝ, (P × ℝ) × S) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => (⟨γ q.1.1 q.1.2, T q.1.1 q.1.2
        ((s.spinorConnectionChart a).symmL ℝ (γ q.1.1 t₀) q.2)⟩ :
          Bundle.TotalSpace S s.spinorCore.Fiber)) ((U ×ˢ J) ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ, (P × ℝ) × S) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => (⟨γ q.1.1 t₀, (T q.1.1 q.1.2).inverse
        ((s.spinorConnectionChart a).symmL ℝ (γ q.1.1 q.1.2) q.2)⟩ :
          Bundle.TotalSpace S s.spinorCore.Fiber)) ((U ×ˢ J) ×ˢ univ) := by
  let e := s.spinorConnectionChart a
  let R (q : P × ℝ) :
      s.spinorCore.Fiber (γ q.1 t₀) →L[ℝ] s.spinorCore.Fiber (γ q.1 q.2) :=
    (T q.1 q.2).restrictScalars ℝ
  have hR (q : P × ℝ) (hq : q ∈ U ×ˢ J) : (R q).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_isHomeomorph
    exact (hT q.1 hq.1 q.2 hq.2).isHomeomorph
  have he₀ : MapsTo (fun q : P × ℝ => γ q.1 t₀) (U ×ˢ J) e.baseSet :=
    fun q hq => he (show (q.1, t₀) ∈ U ×ˢ J from ⟨hq.1, ht₀⟩)
  have he₁ : MapsTo (uncurry γ) (U ×ˢ J) e.baseSet := he
  have hbase : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (fun q => γ q.1 t₀) (U ×ˢ J) := by
    have hpath : ContDiff ℝ ∞ (fun q : P × ℝ => ((q.1, t₀), (0 : S))) :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_const
    have hv := hact.comp hpath.contMDiff.contMDiffOn
      (fun (q : P × ℝ) (hq : q ∈ U ×ˢ J) => ⟨⟨hq.1, ht₀⟩, mem_univ _⟩)
    exact ((e.contMDiffOn_iff (fun (q : P × ℝ) (hq : q ∈ U ×ˢ J) =>
      e.mem_source.mpr (he₀ hq))).mp hv).1
  have h := e.contMDiffOn_inverse_action e hbase he₀ he₁ R hR hact
  apply h.congr
  rintro ⟨⟨p, t⟩, v⟩ hq
  apply congrArg (fun w : s.spinorCore.Fiber (γ p t₀) =>
    (⟨γ p t₀, w⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
  change (T p t).inverse (e.symmL ℝ (γ p t) v) =
    (R (p, t)).inverse (e.symmL ℝ (γ p t) v)
  apply (hR (p, t) hq.1).bijective.1
  rw [(hR (p, t) hq.1).self_apply_inverse]
  exact (hT p hq.1.1 t hq.1.2).self_apply_inverse _

end Smoothability.TangentSpinLift
