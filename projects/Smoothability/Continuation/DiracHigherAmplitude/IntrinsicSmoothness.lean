import Continuation.DiracHigherAmplitude.IntrinsicIntegral

/-! Smoothness of the intrinsic radial transport integral on its original domain. -/

noncomputable section

open Bundle MeasureTheory Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

private local instance smoothSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance smoothSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance smoothSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance smoothSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance smoothSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance smoothSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance smoothSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance smoothSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The intrinsic transport integral is smooth on the same supplied open radial domain. -/
theorem contMDiffOn_spinorRadialTransportIntegral :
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
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, spinorRadialTransportIntegral s ρ k A F (z.1.proj, z.2) z.1.2⟩ :
            TotalSpace S s.spinorCore.Fiber)) {z | (z.1.proj, z.2) ∈ W} := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ U χ hs ht hf hχ hχi hn W hW hWU hstar k A F hA hAi hF z hz
  let a : M := z.1.proj
  let e := χ a
  have hfirst (p : M × E4) : (e p).1 = p.1 := congrArg Prod.fst (hf a p)
  have hn' (q : M × M) (hq : q ∈ e.target) :
      IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ)) :=
    hn q ((ht a ▸ hq).1)
  have hinvfirst (q : M × M) (hq : q ∈ e.target) : (e.symm q).1 = q.1 := by
    have hh := congrArg Prod.fst (e.right_inv hq)
    rwa [hfirst] at hh
  let D : Set (M × E4) := e.source ∩ e ⁻¹' W
  obtain ⟨hD, hDstar⟩ :=
    framed_radial_preimage_isOpen_and_stable c a ρ e (hs a) (hf a) hn' hW hstar
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ, E4)) I ∞ (fun p => (e p).2) D :=
    (contMDiff_snd.comp_contMDiffOn (hχ a)).mono inter_subset_left
  have hmap (p : M × E4) (hp : p ∈ D) : (p.1, (e p).2) ∈ W := by
    rw [← hfirst p, Prod.mk.eta]
    exact hp.2
  have hint := contMDiffOn_originalTransportedRadialIntegral s k hD hDstar
    (fun p => (e p).2) hΦ hmap A F hA hAi hF
  let V : Set (TotalSpace S s.spinorCore.Fiber × M) :=
    {w | (w.1.proj, w.2) ∈ W ∩ e.target}
  have hbase : ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod I) ∞
      (fun w : TotalSpace S s.spinorCore.Fiber × M => (w.1.proj, w.2)) :=
    ((contMDiff_proj (F := S) s.spinorCore.Fiber).comp contMDiff_fst).prodMk contMDiff_snd
  have hV : IsOpen V := (hW.inter e.open_target).preimage hbase.continuous
  have hzV : z ∈ V := by
    refine ⟨hz, ?_⟩
    rw [ht a]
    exact ⟨hWU hz, c.mem_cover a, mem_univ _⟩
  have hcoord : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) 𝓘(ℝ, E4) ∞
      (fun w : TotalSpace S s.spinorCore.Fiber × M => (e.symm (w.1.proj, w.2)).2) V :=
    (contMDiff_snd.comp_contMDiffOn (hχi a)).comp hbase.contMDiffOn (fun _ hw => hw.2)
  have harg := contMDiffOn_fst.prodMk hcoord
  have hnorm (q : M × M) (hq : q ∈ e.target) :
      (q.1, (e.symm q).2) = e.symm q := by
    rw [← hinvfirst q hq, Prod.mk.eta]
  have hmaps : MapsTo
      (fun w : TotalSpace S s.spinorCore.Fiber × M =>
        (w.1, (e.symm (w.1.proj, w.2)).2)) V
      {w | (w.1.proj, w.2) ∈ D} := by
    intro w hw
    change (w.1.proj, (e.symm (w.1.proj, w.2)).2) ∈ D
    rw [hnorm _ hw.2]
    exact ⟨e.map_target hw.2, by simpa only [mem_preimage, e.right_inv hw.2] using hw.1⟩
  have hresult := hint.comp harg hmaps
  have hfinal : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun w : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨w.2, spinorRadialTransportIntegral s ρ k A F (w.1.proj, w.2) w.1.2⟩ :
          TotalSpace S s.spinorCore.Fiber)) V := by
    apply hresult.congr
    intro w hw
    let p : M × E4 := (w.1.proj, (e.symm (w.1.proj, w.2)).2)
    have hp : p ∈ e.source := by
      rw [show p = e.symm (w.1.proj, w.2) from hnorm _ hw.2]
      exact e.map_target hw.2
    have hep : e p = (w.1.proj, w.2) := by
      rw [show p = e.symm (w.1.proj, w.2) from hnorm _ hw.2]
      exact e.right_inv hw.2
    have heq := spinorRadialTransportIntegral_eq_framed s c a ρ e (hs a) (hf a) hn'
      k A F p hp
    have hh := congrArg
      (fun T : s.spinorCore.Fiber p.1 →L[ℂ] s.spinorCore.Fiber (e p).2 =>
        (⟨(e p).2, T w.1.2⟩ : TotalSpace S s.spinorCore.Fiber)) heq
    dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply] at hh ⊢
    change (⟨w.2, spinorRadialTransportIntegral s ρ k A F (w.1.proj, w.2) w.1.2⟩ :
      TotalSpace S s.spinorCore.Fiber) = _
    rw [show e (w.1.proj, (e.symm (w.1.proj, w.2)).2) = (w.1.proj, w.2) from hep]
    rw [hep] at hh
    exact hh
  exact (hfinal.contMDiffAt (hV.mem_nhds hzV)).contMDiffWithinAt

end Smoothability.SpinSpinCCompatibility
