import Continuation.DiracHigherAmplitude.IntrinsicSmoothness
import Continuation.DiracTransportEquation.ExponentialIntegral
import Continuation.DiracTransportEquation.OperatorFamily
import Continuation.DiracTransportEquation.NativeRadialDerivative
import Continuation.DiracNormalPhase.FramedImage

/-! The original higher radial spinor transport equation. -/

noncomputable section

open Bundle MeasureTheory Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)

private local instance equationSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance equationSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance equationSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance equationSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance equationSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance equationSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance equationSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance equationSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance equationSpinorFiniteReal (x : M) :
    FiniteDimensional ℝ (s.spinorCore.Fiber x) := inferInstanceAs (FiniteDimensional ℝ S)

omit [I.Boundaryless] [T2Space M] in
private theorem initial_pullback_continuousOn
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (x : M) (φ : P → M) {D : Set P}
    (hφ : ContMDiffOn 𝓘(ℝ, P) I ∞ φ D) {W : Set (M × M)}
    (hmap : ∀ v ∈ D, (x, φ v) ∈ W)
    (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hAi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : M × TotalSpace S s.spinorCore.Fiber =>
        (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1, z.2.proj) ∈ W})
    (hF : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W}) :
    ContinuousOn (Y := s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x)
      (fun v => (A (x, φ v)).inverse.comp (F (x, φ v))) D := by
  apply continuousOn_clm_apply.mpr
  intro a
  have hsource := hF.comp
    ((contMDiffOn_const (c := (⟨x, a⟩ : TotalSpace S s.spinorCore.Fiber))).prodMk hφ)
      (fun v hv => hmap v hv)
  have hpull := hAi.comp ((contMDiffOn_const (c := x)).prodMk hsource)
    (fun v hv => hmap v hv)
  intro v hv
  exact (FiberBundle.totalSpaceMk_isInducing S s.spinorCore.Fiber x).tendsto_nhds_iff.mpr
    (hpull.continuousOn v hv)

private theorem transport_equation_at
    (ρ : ℝ) (k : ℕ) {W : Set (M × M)} (hW : IsOpen W)
    (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hA : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W})
    (hAi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : M × TotalSpace S s.spinorCore.Fiber =>
        (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1, z.2.proj) ∈ W})
    (hF : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W})
    (x y : M) (hq : (x, y) ∈ W) (hInv : (A (x, y)).IsInvertible)
    (hS : ∀ a : s.spinorCore.Fiber x, MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun z => (⟨z, spinorRadialTransportIntegral s ρ k A F (x, z) a⟩ :
        TotalSpace S s.spinorCore.Fiber)) y) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) →
    y ∈ riemannianExp I M x '' Metric.ball 0 (8 * ρ) →
    (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
      (q.1, riemannianExp I M q.1
        (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) →
    ∀ c₀ : ℝ,
    (∀ a : s.spinorCore.Fiber x,
      s.spinConnection (fun z => A (x, z) a) y
        (mgradient I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) y) +
          c₀ • A (x, y) a = 0) →
    ∀ a : s.spinorCore.Fiber x,
      s.spinConnection (fun z => spinorRadialTransportIntegral s ρ k A F (x, z) a) y
        (mgradient I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ))) y) +
          (c₀ + (k + 1 : ℝ)) • spinorRadialTransportIntegral s ρ k A F (x, y) a =
            F (x, y) a := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro hn hi hstar c₀ hlead a
  let U : Set (TangentSpace I x) := Metric.ball 0 (8 * ρ)
  let φ : TangentSpace I x → M := riemannianExp I M x
  let D : Set (TangentSpace I x) := U ∩ φ ⁻¹' {z | (x, z) ∈ W}
  have hφ : ContMDiffOn 𝓘(ℝ, TangentSpace I x) I ∞ φ U :=
    (contMDiffOn_riemannianExp x).mono hn.subset_expDomain
  have hD : IsOpen D := hφ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
    (hW.preimage (continuous_const.prodMk continuous_id))
  have hball : StarConvex ℝ 0 U := (convex_ball _ _).starConvex hn.zero_mem
  have hDstar : StarConvex ℝ 0 D := by
    apply starConvex_zero_iff.mpr
    intro w hw r hr₀ hr₁
    refine ⟨hball.smul_mem hw.1 hr₀ hr₁, ?_⟩
    have hh := hstar (x, φ w) hw.2 r ⟨hr₀, hr₁⟩
    dsimp only at hh
    rw [hn.riemannianLog_riemannianExp hw.1] at hh
    exact hh
  let B : TangentSpace I x → (s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x) :=
    fun w => (A (x, φ w)).inverse.comp (F (x, φ w))
  have hB : ContinuousOn B D := initial_pullback_continuousOn s x φ
    (hφ.mono inter_subset_left) (fun _ hw => hw.2) A F hAi hF
  let v := riemannianLog I M x U y
  have hvU : v ∈ U := hn.riemannianLog_mem hi
  have hexpv : φ v = y := hn.riemannianExp_riemannianLog hi
  have hvD : v ∈ D := ⟨hvU, by change (x, φ v) ∈ W; rw [hexpv]; exact hq⟩
  let γ : ℝ → M := fun t => φ (t • v)
  have hend : γ 1 = y := by simpa only [γ, one_smul] using hexpv
  have hγAt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 1 := by
    have hφAt := hφ.contMDiffAt
      (Metric.isOpen_ball.mem_nhds (show (1 : ℝ) • v ∈ U by simpa only [one_smul] using hvU))
    have hline : ContDiff ℝ ∞ (fun t : ℝ => t • v) := contDiff_id.smul contDiff_const
    exact (hφAt.comp 1 hline.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hLift : IsOpen {z : TotalSpace S s.spinorCore.Fiber × M | (z.1.proj, z.2) ∈ W} :=
    hW.preimage (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
      continuous_snd)
  have hσA (b : s.spinorCore.Fiber x) : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun z => (⟨z, A (x, z) b⟩ : TotalSpace S s.spinorCore.Fiber)) y := by
    have hh := hA.contMDiffAt (hLift.mem_nhds
      (show ((⟨x, b⟩ : TotalSpace S s.spinorCore.Fiber), y) ∈ _ from hq))
    exact (hh.comp y (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  let T (t : ℝ) : s.spinorCore.Fiber x →L[ℝ] s.spinorCore.Fiber (γ t) :=
    (A (x, γ t)).restrictScalars ℝ
  have hT (b : s.spinorCore.Fiber x) :
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
        (fun t => (⟨γ t, T t b⟩ : TotalSpace S s.spinorCore.Fiber)) univ 1 := by
    have hh : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun z => (⟨z, A (x, z) b⟩ : TotalSpace S s.spinorCore.Fiber)) (γ 1) := by
      rw [hend]
      exact hσA b
    exact hh.comp_mdifferentiableWithinAt 1 hγAt.mdifferentiableWithinAt
  have hTlead (b : s.spinorCore.Fiber x) :
      s.spinConnection.derivAlongWithin γ (fun t => T t b) univ 1 + c₀ • T 1 b = 0 := by
    change s.spinConnection.derivAlongWithin γ (fun t => A (x, γ t) b) univ 1 +
      c₀ • A (x, γ 1) b = 0
    rw [s.spinConnection_derivAlongWithin_normal_radial_section x y U hn hi
      (fun z => A (x, z) b) (hσA b) uniqueDiffWithinAt_univ, hend]
    exact hlead b
  have hEuler := s.spinConnection.derivAlongWithin_radialIntegral_operator_family
    hT hTlead uniqueDiffWithinAt_univ k hD hDstar hB hvD a
  have heval (w : TangentSpace I x) (hw : w ∈ U) :
      spinorRadialTransportIntegral s ρ k A F (x, φ w) a =
        A (x, φ w) ((radialIntegral k B w) a) := by
    have hh := congrArg (fun L : s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber (φ w) => L a)
      (spinorRadialTransportIntegral_exp s ρ x hn k A F w hw)
    exact hh
  have hnear : ∀ᶠ t in 𝓝[univ] (1 : ℝ), t • v ∈ U := by
    rw [nhdsWithin_univ]
    have hline : ContinuousAt (fun t : ℝ => t • v) 1 :=
      continuousAt_id.smul continuousAt_const
    exact hline.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by simpa only [one_smul] using hvU))
  have hsame := s.spinConnection.derivAlongWithin_congr_of_eventuallyEq
    (hnear.mono (fun t ht => heval (t • v) ht))
    (heval ((1 : ℝ) • v) (by simpa only [one_smul] using hvU))
  have hsection := s.spinConnection_derivAlongWithin_normal_radial_section x y U hn hi
    (fun z => spinorRadialTransportIntegral s ρ k A F (x, z) a) (hS a)
      uniqueDiffWithinAt_univ
  have hvalue := heval v hvU
  rw [hexpv] at hvalue
  have hright : T 1 (B v a) = F (x, y) a := by
    change A (x, φ ((1 : ℝ) • v)) ((A (x, φ v)).inverse (F (x, φ v) a)) = _
    rw [one_smul, hexpv]
    exact hInv.self_apply_inverse _
  rw [← hsection, hsame, hvalue]
  have hh := hEuler.trans hright
  dsimp only [T, ContinuousLinearMap.coe_restrictScalars'] at hh
  have hAtOne : A (x, γ 1) ((radialIntegral k B v) a) =
      A (x, y) ((radialIntegral k B v) a) := by rw [hend]
  rw [hAtOne] at hh
  exact hh

/-- The same intrinsic radial integral solves the next original covariant transport equation.
The leading transport law is supplied; all higher-integral regularity is derived internally. -/
theorem spinorRadialTransportIntegral_transport_equation (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) (U : Set (M × M))
      (χ : M → OpenPartialHomeomorph (M × E4) (M × M)),
      (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) →
      (∀ a, (χ a).target = U ∩ ((c.cover a : Set M) ×ˢ univ)) →
      (∀ a p, χ a p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) →
      (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) →
      (∀ q ∈ U, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
      ∀ {W : Set (M × M)}, IsOpen W → W ⊆ U →
      (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
        (q.1, riemannianExp I M q.1
          (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) →
      ∀ (k : ℕ)
        (A F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2),
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} →
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : M × TotalSpace S s.spinorCore.Fiber =>
          (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1, z.2.proj) ∈ W} →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} →
      (∀ q ∈ W, (A q).IsInvertible) →
      ∀ b : M × M → ℝ,
      (∀ q ∈ W, ∀ a : s.spinorCore.Fiber q.1,
        s.spinConnection (fun z => A (q.1, z) a) q.2
          (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
            b q • A q a = 0) →
      ∀ q ∈ W, ∀ a : s.spinorCore.Fiber q.1,
        s.spinConnection (fun z => spinorRadialTransportIntegral s ρ k A F (q.1, z) a) q.2
          (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
            (b q + (k + 1 : ℝ)) • spinorRadialTransportIntegral s ρ k A F q a = F q a := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ U χ hs ht hf hχ hχi hn W hW hWU hstar k A F hA hAi hF hInv b hlead q hq a
  have hSsm := contMDiffOn_spinorRadialTransportIntegral c ρ U χ hs ht hf hχ hχi hn
    hW hWU hstar k A F hA hAi hF
  have hLift : IsOpen {z : TotalSpace S s.spinorCore.Fiber × M | (z.1.proj, z.2) ∈ W} :=
    hW.preimage (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
      continuous_snd)
  have hS (v : s.spinorCore.Fiber q.1) : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun z => (⟨z, spinorRadialTransportIntegral s ρ k A F (q.1, z) v⟩ :
        TotalSpace S s.spinorCore.Fiber)) q.2 := by
    have hh := hSsm.contMDiffAt (hLift.mem_nhds
      (show ((⟨q.1, v⟩ : TotalSpace S s.spinorCore.Fiber), q.2) ∈ _ from hq))
    exact (hh.comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hqt : q ∈ (χ q.1).target := by
    rw [ht]
    exact ⟨hWU hq, c.mem_cover q.1, mem_univ _⟩
  have hi : q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ) := by
    rw [riemannianExp_ball_image_of_framed_chart c q.1 q.1 ρ (χ q.1)
      (c.mem_cover q.1) (hs q.1) (hf q.1)]
    exact hqt
  exact transport_equation_at s ρ k hW A F hA hAi hF q.1 q.2 hq (hInv q hq) hS
    (hn q (hWU hq)) hi hstar (b q) (hlead q hq) a

end Smoothability.SpinSpinCCompatibility
