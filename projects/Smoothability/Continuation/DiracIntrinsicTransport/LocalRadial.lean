import Continuation.DiracChartTransport.RadialDomain
import Continuation.DiracNativeTransport.RadialPatch
import Continuation.DiracIntrinsicTransport.SpinorInverseAction

/-! # Local transport along the retained intrinsic logarithmic radial curves -/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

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
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance

/-- The retained normal chart produces actual complex transport along the intrinsic
same-domain logarithmic radial curves on an open endpoint patch. Both forward and
canonical inverse actions are jointly smooth in endpoints, time and chart coordinates. -/
theorem exists_contMDiffOn_local_radial_spinor_transport :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ → ∀ (a x₀ : M), x₀ ∈ c.cover a →
    ∀ χ : OpenPartialHomeomorph (M × E4) (M × M),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p ∈ χ.target, (χ.symm p).1 = p.1) →
      (∀ p ∈ χ.target,
        TauCeti.Manifold.IsNormalDomain I M p.1 (Metric.ball 0 (8 * ρ))) →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      let γ : (M × M) → ℝ → M := fun q t =>
        TauCeti.Manifold.riemannianExp I M q.1
          (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
      let e := s.spinorConnectionChart x₀
      ∃ N : Set (M × M), IsOpen N ∧ (x₀, x₀) ∈ N ∧ N ⊆ χ.target ∧
        (∀ q ∈ N, γ q 0 = q.1 ∧ γ q 1 = q.2) ∧
        (∀ q ∈ N, ∀ t ∈ Icc (-1 : ℝ) 2, γ q t ∈ e.baseSet) ∧
        ∃ T : ∀ (q : M × M) (t : ℝ),
            s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber (γ q t),
          (∀ q ∈ N, T q 0 = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber q.1)) ∧
          (∀ q ∈ N, ∀ t ∈ Ioo (-1 : ℝ) 2, (T q t).IsInvertible) ∧
          (∀ q ∈ N, ∀ w : s.spinorCore.Fiber q.1,
            ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S)) ∞
              (fun t => (⟨γ q t, T q t w⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                (Ioo (-1 : ℝ) 2)) ∧
          (∀ q ∈ N, ∀ w : s.spinorCore.Fiber q.1, ∀ t ∈ Ioo (-1 : ℝ) 2,
            s.spinConnection.derivAlongWithin (γ q) (fun r => T q r w)
              (Ioo (-1 : ℝ) 2) t = 0) ∧
          (∀ q ∈ N, ∀ v w : s.spinorCore.Fiber q.1, ∀ t ∈ Ioo (-1 : ℝ) 2,
            s.spinorHermitianFiber (γ q t) (T q t v) (T q t w) =
              s.spinorHermitianFiber q.1 v w) ∧
          ContMDiffOn (((I.prod I).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, S))
            (I.prod 𝓘(ℝ, S)) ∞
            (fun z => (⟨γ z.1.1 z.1.2, T z.1.1 z.1.2
              (e.symmL ℝ z.1.1.1 z.2)⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                ((N ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) ∧
          ContMDiffOn (((I.prod I).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, S))
            (I.prod 𝓘(ℝ, S)) ∞
            (fun z => (⟨z.1.1.1, (T z.1.1 z.1.2).inverse
              (e.symmL ℝ (γ z.1.1 z.1.2) z.2)⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                ((N ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ a x₀ hx₀ χ hs hf hb hn hχ hχi
  let κ := extChartAt I x₀
  let ξ : M × M → E4 × E4 := fun q => (κ q.1, (χ.symm q).2)
  let η : (E4 × E4) → ℝ → M := fun p t =>
    TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
      (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
  let γ : (M × M) → ℝ → M := fun q t =>
    TauCeti.Manifold.riemannianExp I M q.1
      (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
  let e := s.spinorConnectionChart x₀
  obtain ⟨Ω, hΩ, hxΩ, -, -, hη, hcover⟩ :=
    exists_framed_radial_spinor_chart_domain c hρ a x₀ hx₀ χ hs hf hχ
  change ContMDiffOn 𝓘(ℝ, (E4 × E4) × ℝ) I ∞ (uncurry η)
    (Ω ×ˢ Ioo (-1 : ℝ) 2) at hη
  have he : MapsTo (uncurry η) (Ω ×ˢ Ioo (-1 : ℝ) 2)
      (s.smoothFrameLiftCover.cover x₀) :=
    fun q hq => (hcover q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)).2
  obtain ⟨A, hA₀, hAi, hAs, hAp, hAh, hAa⟩ :=
    s.exists_contMDiffOn_spinor_chart_transport x₀ hΩ
      (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) hη he
  have hAia := s.contMDiffOn_spinor_chart_inverse_action x₀
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) he A hAi hAa
  obtain ⟨N, hN, hxN, hNs, hparam, hξ, hcurve⟩ :=
    exists_framed_radial_parameter_patch c hρ a x₀ hx₀ χ hs hf hb hn hχi hΩ hxΩ
  change ∀ q ∈ N, η (ξ q) = γ q at hcurve
  have hzero (q : M × M) : γ q 0 = q.1 := by
    simp only [γ, zero_smul, TauCeti.Manifold.riemannianExp_zero]
  have hη₀ (q : M × M) (hq : q ∈ N) : η (ξ q) 0 = q.1 :=
    (congrFun (hcurve q hq) 0).trans (hzero q)
  have hone (q : M × M) (hq : q ∈ N) : γ q 1 = q.2 := by
    change TauCeti.Manifold.riemannianExp I M q.1
      ((1 : ℝ) • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2) = q.2
    rw [one_smul, riemannianLog_eq_framed_inverse c a ρ χ hs hf hb q (hNs hq)
      (hn q (hNs hq))]
    have h := χ.right_inv (hNs hq)
    have hinv : χ.symm q = (q.1, (χ.symm q).2) := Prod.ext (hb q (hNs hq)) rfl
    rw [hinv, hf] at h
    exact congrArg Prod.snd h
  let T (q : M × M) (t : ℝ) :
      s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber (γ q t) := A (ξ q) t
  have hpull : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (E4 × E4) × ℝ) ∞ (fun z => (ξ z.1, z.2)) (N ×ˢ Ioo (-1 : ℝ) 2) :=
    (hξ.comp contMDiff_fst.contMDiffOn
      (fun (z : (M × M) × ℝ) (hz : z ∈ N ×ˢ Ioo (-1 : ℝ) 2) => hz.1)).prodMk_space
      contMDiff_snd.contMDiffOn
  have hpull' : ContMDiffOn (((I.prod I).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, S))
      𝓘(ℝ, ((E4 × E4) × ℝ) × S) ∞ (fun z => ((ξ z.1.1, z.1.2), z.2))
        ((N ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) :=
    (hpull.comp contMDiff_fst.contMDiffOn
      (fun (z : ((M × M) × ℝ) × S)
        (hz : z ∈ (N ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) => hz.1)).prodMk_space
      contMDiff_snd.contMDiffOn
  have hmaps : MapsTo (fun z : ((M × M) × ℝ) × S => ((ξ z.1.1, z.1.2), z.2))
      ((N ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) ((Ω ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) :=
    fun z hz => ⟨⟨(hparam z.1.1 hz.1.1).2, hz.1.2⟩, mem_univ _⟩
  refine ⟨N, hN, hxN, hNs, fun q hq => ⟨hzero q, hone q hq⟩,
    ?_, T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq t ht
    change γ q t ∈ e.baseSet
    rw [← congrFun (hcurve q hq) t]
    exact (hcover (ξ q) (hparam q hq).2 t ht).2
  · intro q hq
    exact hA₀ (ξ q) (hparam q hq).2
  · intro q hq t ht
    exact hAi (ξ q) (hparam q hq).2 t ht
  · intro q hq w
    have h := hAs (ξ q) (hparam q hq).2 w
    rw [hcurve q hq] at h
    exact h
  · intro q hq w t ht
    have h := hAp (ξ q) (hparam q hq).2 w t ht
    rw [hcurve q hq] at h
    exact h
  · intro q hq v w t ht
    have h := hAh (ξ q) (hparam q hq).2 v w t ht
    rw [hcurve q hq, hzero] at h
    exact h
  · apply (hAa.comp hpull' hmaps).congr
    intro z hz
    dsimp only [Function.comp_apply]
    rw [hη₀ z.1.1 hz.1.1, congrFun (hcurve z.1.1 hz.1.1) z.1.2]
  · apply (hAia.comp hpull' hmaps).congr
    intro z hz
    dsimp only [Function.comp_apply]
    rw [hη₀ z.1.1 hz.1.1, congrFun (hcurve z.1.1 hz.1.1) z.1.2]

end Smoothability.SpinSpinCCompatibility
