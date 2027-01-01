import Continuation.DiracChartTransport.RadialDomain
import Continuation.DiracChartTransport.SpinorChartFundamental

/-! # Parallel spinors along the same framed radial family

The normal chart witnesses are kept fixed. A proved local restriction supplies smooth
parallel spinors for the original connection, including time zero and time one.
-/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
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

/-- Every retained framed normal chart has a neighborhood of each zero parameter on
which the actual radial spinor equation has a smooth fundamental family. Its original
lifts are parallel, preserve the Hermitian pairing and respect complex scalars. -/
theorem exists_framed_radial_spinor_fundamental :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ → ∀ (a x₀ : M), x₀ ∈ c.cover a →
    ∀ χ : OpenPartialHomeomorph (M × E4) (M × M),
    χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
    (∀ p, χ p = (p.1, TauCeti.Manifold.riemannianExp I M p.1
      (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
    let κ := extChartAt I x₀
    let γ : (E4 × E4) → ℝ → M := fun p t =>
      TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
        (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
    let e := s.spinorConnectionChart x₀
    ∃ Ω : Set (E4 × E4), IsOpen Ω ∧ (κ x₀, 0) ∈ Ω ∧
      (∀ p ∈ Ω, p.1 ∈ κ.target ∧ κ.symm p.1 ∈ c.cover a ∧
        p.2 ∈ Metric.ball 0 (8 * ρ)) ∧
      (∀ p, γ p 0 = κ.symm p.1) ∧
      ContMDiffOn 𝓘(ℝ, (E4 × E4) × ℝ) I ∞ (uncurry γ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
      (∀ p ∈ Ω, ∀ t ∈ Icc (-1 : ℝ) 2,
        (κ.symm p.1, t • p.2) ∈ χ.source ∧
        γ p t ∈ s.smoothFrameLiftCover.cover x₀) ∧
      ∃ Φ : (E4 × E4) → ℝ → S →L[ℝ] S,
        ContDiffOn ℝ ∞ (uncurry Φ) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
        (∀ p ∈ Ω, Φ p 0 = ContinuousLinearMap.id ℝ S) ∧
        (∀ p ∈ Ω, ∀ t ∈ Ioo (-1 : ℝ) 2, (Φ p t).IsInvertible) ∧
        ContDiffOn ℝ ∞ (fun q => (Φ q.1 q.2).inverse) (Ω ×ˢ Ioo (-1 : ℝ) 2) ∧
        ContMDiffOn 𝓘(ℝ, ((E4 × E4) × ℝ) × S) (I.prod 𝓘(ℝ, S)) ∞
          (fun q => (⟨γ q.1.1 q.1.2, e.symmL ℝ (γ q.1.1 q.1.2)
            (Φ q.1.1 q.1.2 q.2)⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
          ((Ω ×ˢ Ioo (-1 : ℝ) 2) ×ˢ univ) ∧
        (∀ p ∈ Ω, ∀ v : S, ∀ t ∈ Ioo (-1 : ℝ) 2,
          s.spinConnection.derivAlongWithin (γ p)
            (fun r => e.symmL ℝ (γ p r) (Φ p r v)) (Ioo (-1 : ℝ) 2) t = 0) ∧
        (∀ p ∈ Ω, ∀ v w : S, ∀ t ∈ Ioo (-1 : ℝ) 2,
          s.spinorHermitianFiber (γ p t) (e.symmL ℝ (γ p t) (Φ p t v))
            (e.symmL ℝ (γ p t) (Φ p t w)) = spinorHermitian v w) ∧
        ∀ p ∈ Ω, ∀ z : ℂ, ∀ v : S, ∀ t ∈ Ioo (-1 : ℝ) 2,
          e.symmL ℝ (γ p t) (Φ p t (z • v)) = z • e.symmL ℝ (γ p t) (Φ p t v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ a x₀ hx₀ χ hs hf hχ
  obtain ⟨Ω, hΩ, hxΩ, hbase, hzero, hγ, hcover⟩ :=
    exists_framed_radial_spinor_chart_domain c hρ a x₀ hx₀ χ hs hf hχ
  let κ := extChartAt I x₀
  let γ : (E4 × E4) → ℝ → M := fun p t =>
    TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
      (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
  have he : MapsTo (uncurry γ) (Ω ×ˢ Ioo (-1 : ℝ) 2)
      (s.smoothFrameLiftCover.cover x₀) :=
    fun q hq => (hcover q.1 hq.1 q.2 (Ioo_subset_Icc_self hq.2)).2
  obtain ⟨Φ, hΦ, hinit, hinv, hinvs, hlift, hpar, hpair, hcomplex⟩ :=
    s.exists_contDiffOn_spinor_chart_parallel_fundamental x₀ hΩ
      (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) hγ he
  exact ⟨Ω, hΩ, hxΩ, hbase, hzero, hγ, hcover, Φ,
    hΦ, hinit, hinv, hinvs, hlift, hpar, hpair, hcomplex⟩

end Smoothability.SpinSpinCCompatibility
