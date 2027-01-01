import Continuation.DiracIntrinsicTransport.All
import Continuation.DiracNormalPhase.ActualPhase

/-! Producer-based consumers for original intrinsic transport and reparameterization. -/

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff

namespace Smoothability.DiracIntrinsicTransportConsumer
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

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [T2Space M]

-- Two actual producers, for the original and reversed curves, yield inverse endpoints.
example (a : M) {U : Set P} (hU : IsOpen U) {γ : P → ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (uncurry γ) (U ×ˢ Ioo (-1 : ℝ) 2))
    (he : MapsTo (uncurry γ) (U ×ˢ Ioo (-1 : ℝ) 2) (s.smoothFrameLiftCover.cover a)) :
    ∃ T : ∀ p : P, ∀ t : ℝ, s.spinorCore.Fiber (γ p 0) →L[ℂ] s.spinorCore.Fiber (γ p t),
    ∃ R : ∀ p : P, ∀ t : ℝ, s.spinorCore.Fiber (γ p 1) →L[ℂ]
        s.spinorCore.Fiber (γ p (1 - t)),
      (∀ p ∈ U, T p 0 = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber (γ p 0))) ∧
      (∀ p ∈ U, R p 0 = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber (γ p 1))) ∧
      (∀ p ∈ U, ∀ v : s.spinorCore.Fiber (γ p 0),
        MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
          (fun t => (⟨γ p t, T p t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
            (Ioo (-1 : ℝ) 2) ∧ ∀ t ∈ Ioo (-1 : ℝ) 2,
          s.spinConnection.derivAlongWithin (γ p) (fun r => T p r v)
            (Ioo (-1 : ℝ) 2) t = 0) ∧
      (∀ p ∈ U, ∀ v : s.spinorCore.Fiber (γ p 1),
        MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
          (fun t => (⟨γ p (1 - t), R p t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
            (Ioo (-1 : ℝ) 2) ∧ ∀ t ∈ Ioo (-1 : ℝ) 2,
          s.spinConnection.derivAlongWithin (fun r => γ p (1 - r)) (fun r => R p r v)
            (Ioo (-1 : ℝ) 2) t = 0) ∧
      (∀ p ∈ U, (T p 1).IsInvertible) ∧
      ∀ p ∈ U, R p 1 = (T p 1).inverse := by
  have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hone : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  obtain ⟨T, hT₀, hTi, hTs, hTp, -, -⟩ :=
    s.exists_contMDiffOn_spinor_chart_transport a hU hzero hγ he
  let α : ℝ → ℝ := fun t => 1 - t
  have hα : Differentiable ℝ α := (differentiable_const (1 : ℝ)).sub differentiable_id
  have hα₀ : α 0 = 1 := sub_zero 1
  have hα₁ : α 1 = 0 := sub_self 1
  have hαJ : MapsTo α (Ioo (-1 : ℝ) 2) (Ioo (-1 : ℝ) 2) := by
    intro t ht
    dsimp only [α]
    constructor <;> linarith [ht.1, ht.2]
  have hpull : ContDiff ℝ ∞ (fun q : P × ℝ => (q.1, α q.2)) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hrev := hγ.comp hpull.contMDiff.contMDiffOn
    (fun (q : P × ℝ) (hq : q ∈ U ×ˢ Ioo (-1 : ℝ) 2) => ⟨hq.1, hαJ hq.2⟩)
  change ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (uncurry (fun p t => γ p (α t)))
    (U ×ˢ Ioo (-1 : ℝ) 2) at hrev
  have her : MapsTo (uncurry (fun p t => γ p (α t))) (U ×ˢ Ioo (-1 : ℝ) 2)
      (s.smoothFrameLiftCover.cover a) :=
    fun q hq => he (show (q.1, α q.2) ∈ U ×ˢ Ioo (-1 : ℝ) 2 from ⟨hq.1, hαJ hq.2⟩)
  obtain ⟨R, hR₀, -, hRs, hRp, -, -⟩ :=
    s.exists_contMDiffOn_spinor_chart_transport a hU hzero hrev her
  refine ⟨T, R, hT₀, hR₀, ?_, ?_, fun p hp => hTi p hp 1 hone, ?_⟩
  · exact fun p hp v => ⟨(hTs p hp v).mdifferentiableOn (by simp), hTp p hp v⟩
  · exact fun p hp v => ⟨(hRs p hp v).mdifferentiableOn (by simp), hRp p hp v⟩
  intro p hp
  apply ContinuousLinearMap.ext
  intro w
  have hTs' (v : s.spinorCore.Fiber (γ p 0)) :=
    (hTs p hp v).mdifferentiableOn (by simp)
  have hRs' := (hRs p hp w).mdifferentiableOn (by simp)
  have hi : R p 0 w = T p (α 0) ((T p 1).inverse w) := by
    rw [hα₀, hR₀ p hp]
    exact ((hTi p hp 1 hone).self_apply_inverse w).symm
  have h := s.spinor_parallel_eq_reparameterized_of_initial
    (convex_Ioo (-1 : ℝ) 2) hzero (hTs' ((T p 1).inverse w))
    hα.differentiableOn hαJ hRs' (hTp p hp _) (hRp p hp w) hi 1 hone
  rw [hα₁, hT₀ p hp] at h
  exact h

end Smoothability.DiracIntrinsicTransportConsumer

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

private local instance radialSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance radialSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance radialSpinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance radialSpinorVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance radialSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance radialSpinorChart (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance

-- The original metric supplies the radius/charts; the new producer supplies actual
-- parallel maps. Both actions below use the original total space, with no product replacement.
example (x₀ : M) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0, ∃ N : Set (M × M), IsOpen N ∧ (x₀, x₀) ∈ N ∧
    ∃ R : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ q ∈ N, (R q).IsInvertible) ∧
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, R (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ N} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
          (⟨z.1, (R (z.1, z.2.proj)).inverse z.2.2⟩ :
            Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ N} ∧
      ∀ q ∈ N, ∀ v : s.spinorCore.Fiber q.1,
        let γ : ℝ → M := fun t => TauCeti.Manifold.riemannianExp I M q.1
          (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
        γ 0 = q.1 ∧ γ 1 = q.2 ∧
        ∃ Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t), Z 0 = v ∧ Z 1 = R q v ∧
          MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
            (fun t => (⟨γ t, Z t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, s.spinConnection.derivAlongWithin γ Z (Icc 0 1) t = 0 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  obtain ⟨ρ, hρ, U, -, hn, -, -, -, -, hcharts⟩ := exists_normal_density_phase_charts c
  obtain ⟨χ, hs, -, hf, hχ, hχi, -, hb, -, -, -, -, -⟩ := hcharts x₀
  obtain ⟨N, hN, hxN, -, hends, hcover, T, hinit, hinv, htime, hpar, -, hact, hiact⟩ :=
    exists_contMDiffOn_local_radial_spinor_transport c hρ x₀ x₀ (c.mem_cover x₀)
      χ hs hf hb (fun q _ => hn q.1) hχ hχi
  let γ : (M × M) → ℝ → M := fun q t => TauCeti.Manifold.riemannianExp I M q.1
    (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
  change ∀ q ∈ N, γ q 0 = q.1 ∧ γ q 1 = q.2 at hends
  let e := s.spinorConnectionChart x₀
  let R (q : M × M) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2 := T q 1
  have hzero : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := by norm_num
  have hone : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hbase (q : M × M) (hq : q ∈ N) : q.1 ∈ e.baseSet := by
    have h := hcover q hq 0 hzero
    change γ q 0 ∈ e.baseSet at h
    rwa [(hends q hq).1] at h
  have hend (q : M × M) (hq : q ∈ N) : q.2 ∈ e.baseSet := by
    have h := hcover q hq 1 (Ioo_subset_Icc_self hone)
    change γ q 1 ∈ e.baseSet at h
    rwa [(hends q hq).2] at h
  have hι : ContMDiff ((I.prod I).prod 𝓘(ℝ, S))
      (((I.prod I).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, S)) ∞
        (fun z : (M × M) × S => ((z.1, (1 : ℝ)), z.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  have hmaps : MapsTo (fun z : (M × M) × S => ((z.1, (1 : ℝ)), z.2))
      (N ×ˢ univ) ((N ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) :=
    fun z hz => ⟨⟨hz.1, hone⟩, hz.2⟩
  have hforward : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => (⟨z.1.2, R z.1 (e.symmL ℝ z.1.1 z.2)⟩ :
        Bundle.TotalSpace S s.spinorCore.Fiber)) (N ×ˢ univ) := by
    apply (hact.comp hι.contMDiffOn hmaps).congr
    intro z hz
    change (⟨z.1.2, R z.1 (e.symmL ℝ z.1.1 z.2)⟩ :
      Bundle.TotalSpace S s.spinorCore.Fiber) =
        ⟨γ z.1 1, T z.1 1 (e.symmL ℝ z.1.1 z.2)⟩
    rw [(hends z.1 hz.1).2]
    rfl
  have hbackward : ContMDiffOn ((I.prod I).prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => (⟨z.1.1, (R z.1).inverse (e.symmL ℝ z.1.2 z.2)⟩ :
        Bundle.TotalSpace S s.spinorCore.Fiber)) (N ×ˢ univ) := by
    apply (hiact.comp hι.contMDiffOn hmaps).congr
    intro z hz
    change (⟨z.1.1, (R z.1).inverse (e.symmL ℝ z.1.2 z.2)⟩ :
      Bundle.TotalSpace S s.spinorCore.Fiber) =
        ⟨z.1.1, (T z.1 1).inverse (e.symmL ℝ (γ z.1 1) z.2)⟩
    rw [(hends z.1 hz.1).2]
    rfl
  have hforward' := e.contMDiffOn_fiberwise_apply hbase (fun q => R q) hforward
  let N' : Set (M × M) := {q | q.swap ∈ N}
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
      {z | (z.1, z.2.proj) ∈ N} {z | (z.1.proj, z.2) ∈ N'} := fun _ hz => hz
  have hbackward' := hb'.comp hswap'.contMDiffOn hswapMaps
  refine ⟨ρ, hρ, N, hN, hxN, R, fun q hq => hinv q hq 1 hone,
    hforward', hbackward', ?_⟩
  intro q hq v
  have hmd := (htime q hq v).mdifferentiableOn (by simp)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨(hends q hq).1, (hends q hq).2, fun t => T q t v,
    ?_, rfl, hmd.mono hsub, ?_⟩
  · exact congrArg (fun A : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1 => A v)
      (hinit q hq)
  · intro t ht
    exact s.spinConnection.derivAlongWithin_eq_zero_mono (hmd t (hsub ht))
      hsub (hpar q hq v t (hsub ht))

end Smoothability.SpinSpinCCompatibility
