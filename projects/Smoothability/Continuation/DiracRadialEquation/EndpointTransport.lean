import Continuation.DiracRadialEquation.RadialEndpoint
import Continuation.DiracRadialGluing.GlobalRadial
import Continuation.DiracNormalPhase.FramedImage

/-! # Original smooth radial endpoint transport and its covariant equation -/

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
/-- The retained normal charts yield original endpoint transport over a radially stable
neighborhood of the whole diagonal. It preserves both chiral sectors and the Hermitian
pairing, has smooth forward/inverse actions, and solves the original radial equation. -/
theorem exists_radial_spinor_endpoint_transport :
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
        (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, (q.1, γ q r) ∈ W) ∧
        ∃ R : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
          (∀ x, R (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
          (∀ q ∈ W, (R q).IsInvertible) ∧
          (∀ q ∈ W, ∀ v w : s.spinorCore.Fiber q.1,
            s.spinorHermitianFiber q.2 (R q v) (R q w) = s.spinorHermitianFiber q.1 v w) ∧
          ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
              (⟨z.2, R (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                {z | (z.1.proj, z.2) ∈ W} ∧
          ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
            (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
              (⟨z.1, (R (z.1, z.2.proj)).inverse z.2.2⟩ :
                Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ W} ∧
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
            R q (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨q.1, v⟩)).2 =
              (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨q.2, R q v⟩)).2) ∧
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
            R q (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨q.1, v⟩)).2 =
              (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨q.2, R q v⟩)).2) ∧
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
            ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S)) ∞
              (fun t => (⟨γ q t, R (q.1, γ q t) v⟩ :
                Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              s.spinConnection.derivAlongWithin (γ q) (fun r => R (q.1, γ q r) v)
                (Icc 0 1) t = 0) ∧
          ∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
            s.spinConnection (fun y => R (q.1, y) v) q.2
              (TauCeti.Manifold.mgradient I
                (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) = 0 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ χ hs hf hb hn hχ hχi
  let γ : (M × M) → ℝ → M := fun q t => TauCeti.Manifold.riemannianExp I M q.1
    (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
  obtain ⟨W, hW, hdiag, htargets, hends, hstable, T, hinit, hinv, htime, hpar,
      hherm, hact, hiact, hscale⟩ :=
    exists_contMDiffOn_radial_spinor_transport c hρ χ hs hf hb hn hχ hχi
  change ∀ q ∈ W, γ q 0 = q.1 ∧ γ q 1 = q.2 at hends
  let R (q : M × M) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2 := T q 1
  have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hone : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hscale₁ (q : M × M) (hq : q ∈ W) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      T (q.1, γ q r) 1 = T q r := by
    have h := hscale q hq r hr 1 hone
    change T (q.1, γ q r) 1 = T q (r * 1) at h
    rwa [mul_one] at h
  have hparK (q : M × M) (hq : q ∈ W) (v : s.spinorCore.Fiber q.1)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      s.spinConnection.derivAlongWithin (γ q) (fun r => T q r v) (Icc 0 1) t = 0 :=
    s.spinConnection.derivAlongWithin_eq_zero_mono
      (((htime q hq v).mdifferentiableOn (by simp)) t (hsub ht)) hsub
      (hpar q hq v t (hsub ht))
  have hnormal (q : M × M) (hq : q ∈ W) :
      TauCeti.Manifold.IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ)) := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (htargets hq)
    exact hn a q ha
  have himage (q : M × M) (hq : q ∈ W) :
      q.2 ∈ TauCeti.Manifold.riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ) := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp (htargets hq)
    have hsource : (χ a).symm q ∈ (χ a).source := (χ a).symm.map_source ha
    rw [hs a] at hsource
    have hbase : q.1 ∈ c.cover a := by
      rw [← hb a q ha]
      exact hsource.1
    rw [riemannianExp_ball_image_of_framed_chart c a q.1 ρ (χ a) hbase (hs a) (hf a)]
    exact ha
  have hpde := s.covariantDerivative_radial_endpoint_eq_zero
    (fun x => Metric.ball (0 : TangentSpace I x) (8 * ρ)) hW hnormal himage T hparK
    (hact.mdifferentiableOn (by simp)) hscale₁
  refine ⟨W, hW, hdiag, htargets, hends, fun q hq r hr => (hstable q hq r hr).1,
    R, ?_, fun q hq => hinv q hq 1 hone, ?_, hact, hiact, ?_, ?_, ?_, hpde⟩
  · intro x
    have h := hscale (x, x) (hdiag x) 0 (by norm_num) 1 hone
    change T (x, γ (x, x) 0) 1 = T (x, x) (0 * 1) at h
    rw [(hends (x, x) (hdiag x)).1, zero_mul, hinit (x, x) (hdiag x)] at h
    exact h
  · intro q hq v w
    have h := hherm q hq v w 1 hone
    change s.spinorHermitianFiber (γ q 1) (T q 1 v) (T q 1 w) =
      s.spinorHermitianFiber q.1 v w at h
    rw [(hends q hq).2] at h
    exact h
  · intro q hq v
    have h := s.spinor_parallel_transport_positiveProjection (γ := γ q) (T := T q)
      (convex_Ioo (-1 : ℝ) 2) hzero
      (fun w => (htime q hq w).mdifferentiableOn (by simp)) (hpar q hq) (hinit q hq)
      1 hone v
    rw [(hends q hq).1, (hends q hq).2] at h
    exact h
  · intro q hq v
    have h := s.spinor_parallel_transport_negativeProjection (γ := γ q) (T := T q)
      (convex_Ioo (-1 : ℝ) 2) hzero
      (fun w => (htime q hq w).mdifferentiableOn (by simp)) (hpar q hq) (hinit q hq)
      1 hone v
    rw [(hends q hq).1, (hends q hq).2] at h
    exact h
  · intro q hq v
    have hEq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : R (q.1, γ q r) v = T q r v :=
      congrArg (fun A : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber (γ q r) => A v)
        (hscale₁ q hq r hr)
    refine ⟨?_, ?_⟩
    · apply ((htime q hq v).mono hsub).congr
      intro t ht
      exact congrArg (fun w : s.spinorCore.Fiber (γ q t) =>
        (⟨γ q t, w⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (hEq t ht)
    · intro t ht
      exact (s.spinConnection.derivAlongWithin_congr hEq (hEq t ht)).trans (hparK q hq v t ht)

end Smoothability.SpinSpinCCompatibility
