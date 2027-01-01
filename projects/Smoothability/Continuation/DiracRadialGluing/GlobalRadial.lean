import Continuation.DiracRadialGluing.ParallelGluing
import Continuation.DiracRadialGluing.StableDomain
import Continuation.DiracIntrinsicTransport.ParallelReparameterization
import Continuation.DiracIntrinsicTransport.LocalRadial
import Continuation.DiracIntrinsicTransport.FiberAction

/-! # Gluing the retained intrinsic radial spinor transport -/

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

/-- The retained normal charts yield one original parallel transport family over an
open radially stable neighborhood of the whole diagonal. Both endpoint actions are smooth
on the original spinor total space. Shortened radial paths give the same parallel map.
The transport time laws concern exactly `(-1,2)`. -/
theorem exists_contMDiffOn_radial_spinor_transport :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ →
    ∀ χ : M → OpenPartialHomeomorph (M × E4) (M × M),
      (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) →
      (∀ a p, χ a p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ a, ∀ p ∈ (χ a).target, ((χ a).symm p).1 = p.1) →
      (∀ a, ∀ p ∈ (χ a).target,
        TauCeti.Manifold.IsNormalDomain I M p.1 (Metric.ball 0 (8 * ρ))) →
      (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) →
      (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) →
      let γ : (M × M) → ℝ → M := fun q t =>
        TauCeti.Manifold.riemannianExp I M q.1
          (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
      ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧ W ⊆ ⋃ a, (χ a).target ∧
        (∀ q ∈ W, γ q 0 = q.1 ∧ γ q 1 = q.2) ∧
        (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
          (q.1, γ q r) ∈ W ∧ ∀ t : ℝ, γ (q.1, γ q r) t = γ q (r * t)) ∧
        ∃ T : ∀ (q : M × M) (t : ℝ),
            s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber (γ q t),
          (∀ q ∈ W, T q 0 = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber q.1)) ∧
          (∀ q ∈ W, ∀ t ∈ Ioo (-1 : ℝ) 2, (T q t).IsInvertible) ∧
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
            ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S)) ∞
              (fun t => (⟨γ q t, T q t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                (Ioo (-1 : ℝ) 2)) ∧
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, ∀ t ∈ Ioo (-1 : ℝ) 2,
            s.spinConnection.derivAlongWithin (γ q) (fun r => T q r v)
              (Ioo (-1 : ℝ) 2) t = 0) ∧
          (∀ q ∈ W, ∀ v w : s.spinorCore.Fiber q.1, ∀ t ∈ Ioo (-1 : ℝ) 2,
            s.spinorHermitianFiber (γ q t) (T q t v) (T q t w) =
              s.spinorHermitianFiber q.1 v w) ∧
          ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
              (⟨z.2, T (z.1.proj, z.2) 1 z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                {z | (z.1.proj, z.2) ∈ W} ∧
          ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
              (⟨z.1, (T (z.1, z.2.proj) 1).inverse z.2.2⟩ :
                Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ W} ∧
          ∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 2,
            T (q.1, γ q r) t = T q (r * t) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ χ hs hf hb hn hχ hχi
  classical
  let γ : (M × M) → ℝ → M := fun q t =>
    TauCeti.Manifold.riemannianExp I M q.1
      (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
  choose N hN hxN hNs hends hcover A hinit hinv htime hpar hherm hact hiact using
    fun a => exists_contMDiffOn_local_radial_spinor_transport c hρ a a (c.mem_cover a)
      (χ a) (hs a) (hf a) (hb a) (hn a) (hχ a) (hχi a)
  change ∀ a, ∀ q ∈ N a, γ q 0 = q.1 ∧ γ q 1 = q.2 at hends
  have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hone : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  obtain ⟨T, hlocal, hT₀, hfield⟩ :=
    s.exists_spinor_parallel_transport_iUnion N (γ := γ) (convex_Ioo (-1 : ℝ) 2)
      hzero A hinit
      (fun a q hq v => (htime a q hq v).mdifferentiableOn (by simp)) hpar
  let W : Set (M × M) := ⋃ a, N a
  have hproj : ContMDiff (I.prod 𝓘(ℝ, S)) I ∞
      (Bundle.TotalSpace.proj : Bundle.TotalSpace S s.spinorCore.Fiber → M) :=
    contMDiff_proj s.spinorCore.Fiber
  have hlocalAct (a : M) :
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, T (z.1.proj, z.2) 1 z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ N a} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
          (⟨z.1, (T (z.1, z.2.proj) 1).inverse z.2.2⟩ :
            Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ N a} := by
    let e := s.spinorConnectionChart a
    let R (q : M × M) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2 := T q 1
    have hbase (q : M × M) (hq : q ∈ N a) : q.1 ∈ e.baseSet := by
      have h := hcover a q hq 0 (Ioo_subset_Icc_self hzero)
      change γ q 0 ∈ e.baseSet at h
      rwa [(hends a q hq).1] at h
    have hend (q : M × M) (hq : q ∈ N a) : q.2 ∈ e.baseSet := by
      have h := hcover a q hq 1 (Ioo_subset_Icc_self hone)
      change γ q 1 ∈ e.baseSet at h
      rwa [(hends a q hq).2] at h
    have hι : ContMDiff ((I.prod I).prod 𝓘(ℝ, S))
        (((I.prod I).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, S)) ∞
          (fun z : (M × M) × S => ((z.1, (1 : ℝ)), z.2)) :=
      (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
    have hmaps : MapsTo (fun z : (M × M) × S => ((z.1, (1 : ℝ)), z.2))
        (N a ×ˢ univ) ((N a ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) :=
      fun z hz => ⟨⟨hz.1, hone⟩, hz.2⟩
    have hforward : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞
        (fun z => (⟨z.1.2, R z.1 (e.symmL ℝ z.1.1 z.2)⟩ :
          Bundle.TotalSpace S s.spinorCore.Fiber)) (N a ×ˢ univ) := by
      apply ((hact a).comp hι.contMDiffOn hmaps).congr
      intro z hz
      change (⟨z.1.2, T z.1 1 (e.symmL ℝ z.1.1 z.2)⟩ :
        Bundle.TotalSpace S s.spinorCore.Fiber) =
          ⟨γ z.1 1, A a z.1 1 (e.symmL ℝ z.1.1 z.2)⟩
      rw [hlocal a z.1 hz.1 1 hone, (hends a z.1 hz.1).2]
      rfl
    have hbackward : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞
        (fun z => (⟨z.1.1, (R z.1).inverse (e.symmL ℝ z.1.2 z.2)⟩ :
          Bundle.TotalSpace S s.spinorCore.Fiber)) (N a ×ˢ univ) := by
      apply ((hiact a).comp hι.contMDiffOn hmaps).congr
      intro z hz
      change (⟨z.1.1, (T z.1 1).inverse (e.symmL ℝ z.1.2 z.2)⟩ :
        Bundle.TotalSpace S s.spinorCore.Fiber) =
          ⟨z.1.1, (A a z.1 1).inverse (e.symmL ℝ (γ z.1 1) z.2)⟩
      rw [hlocal a z.1 hz.1 1 hone, (hends a z.1 hz.1).2]
      rfl
    have hforward' := e.contMDiffOn_fiberwise_apply hbase (fun q => R q) hforward
    let N' : Set (M × M) := {q | q.swap ∈ N a}
    have hswap : ContMDiff ((I.prod I).prod 𝓘(ℝ, S)) ((I.prod I).prod 𝓘(ℝ, S)) ∞
        (fun z : (M × M) × S => (z.1.swap, z.2)) :=
      (contMDiff_fst.snd.prodMk contMDiff_fst.fst).prodMk contMDiff_snd
    have hback := hbackward.comp hswap.contMDiffOn
      (fun (z : (M × M) × S) (hz : z ∈ N' ×ˢ univ) => ⟨hz.1, hz.2⟩)
    have hb' := e.contMDiffOn_fiberwise_apply
      (N := N') (fun q hq => hend q.swap hq) (fun q => (R q.swap).inverse) hback
    have hswap' : ContMDiff (I.prod (I.prod 𝓘(ℝ, S))) ((I.prod 𝓘(ℝ, S)).prod I) ∞
        (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber => (z.2, z.1)) :=
      contMDiff_snd.prodMk contMDiff_fst
    have hswapMaps : MapsTo (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber => (z.2, z.1))
        {z | (z.1, z.2.proj) ∈ N a} {z | (z.1.proj, z.2) ∈ N'} := fun _ hz => hz
    exact ⟨hforward', hb'.comp hswap'.contMDiffOn hswapMaps⟩
  have hforwardW : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, T (z.1.proj, z.2) 1 z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W} := by
    change ContMDiffOn _ _ ∞ _ ((fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
      (z.1.proj, z.2)) ⁻¹' ⋃ a, N a)
    rw [preimage_iUnion]
    apply ContMDiffOn.iUnion_of_isOpen (fun a => (hlocalAct a).1)
    intro a
    exact (hN a).preimage ((hproj.continuous.comp continuous_fst).prodMk continuous_snd)
  have hbackwardW : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
        (⟨z.1, (T (z.1, z.2.proj) 1).inverse z.2.2⟩ :
          Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ W} := by
    change ContMDiffOn _ _ ∞ _ ((fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
      (z.1, z.2.proj)) ⁻¹' ⋃ a, N a)
    rw [preimage_iUnion]
    apply ContMDiffOn.iUnion_of_isOpen (fun a => (hlocalAct a).2)
    intro a
    exact (hN a).preimage (continuous_fst.prodMk (hproj.continuous.comp continuous_snd))
  obtain ⟨V, hV, hdiagV, hVW, hrad⟩ :=
    exists_radial_stable_neighborhood c hρ χ hs hf hb hn (isOpen_iUnion hN)
      (fun x => mem_iUnion.mpr ⟨x, hxN x⟩)
  change ∀ q ∈ V, ∀ r ∈ Icc (0 : ℝ) 1,
    (q.1, γ q r) ∈ V ∧ ∀ t : ℝ, γ (q.1, γ q r) t = γ q (r * t) at hrad
  refine ⟨V, hV, hdiagV, hVW.trans (iUnion_mono fun a => hNs a), ?_, hrad,
    T, fun q hq => hT₀ q (hVW hq), ?_, ?_, ?_, ?_,
    hforwardW.mono (fun z hz => hVW hz), hbackwardW.mono (fun z hz => hVW hz), ?_⟩
  · intro q hq
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hVW hq)
    exact hends a q ha
  · intro q hq t ht
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hVW hq)
    rw [hlocal a q ha t ht]
    exact hinv a q ha t ht
  · intro q hq v
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hVW hq)
    apply (htime a q ha v).congr
    intro t ht
    exact congrArg (fun B : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber (γ q t) =>
      (⟨γ q t, B v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (hlocal a q ha t ht)
  · exact fun q hq v => (hfield q (hVW hq) v).2
  · intro q hq v w t ht
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hVW hq)
    rw [hlocal a q ha t ht]
    exact hherm a q ha v w t ht
  · intro q hq r hr t ht
    let q' : M × M := (q.1, γ q r)
    have hq' : q' ∈ V := (hrad q hq r hr).1
    have hcurve : γ q' = γ q ∘ (fun u : ℝ => r * u) :=
      funext (hrad q hq r hr).2
    have hmaps : MapsTo (fun u : ℝ => r * u) (Ioo (-1 : ℝ) 2) (Ioo (-1 : ℝ) 2) := by
      intro u hu
      exact (convex_Ioo (-1 : ℝ) 2).smul_mem_of_zero_mem hzero hu hr
    ext v
    have hZ := (hfield q (hVW hq) v).1
    have hZp := (hfield q (hVW hq) v).2
    have hW := (hfield q' (hVW hq') v).1
    have hWp := (hfield q' (hVW hq') v).2
    rw [hcurve] at hW hWp
    have hi : T q' 0 v = T q (r * 0) v := by
      rw [mul_zero, hT₀ q' (hVW hq'), hT₀ q (hVW hq)]
      rfl
    exact s.spinor_parallel_eq_reparameterized_of_initial
      (convex_Ioo (-1 : ℝ) 2) hzero hZ
      ((differentiable_const r).mul differentiable_id).differentiableOn hmaps hW hZp hWp hi t ht

end Smoothability.SpinSpinCCompatibility
