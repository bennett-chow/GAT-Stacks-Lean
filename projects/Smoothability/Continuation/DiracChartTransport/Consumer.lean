import Continuation.DiracChartTransport.All

/-! Actual normal geometry produces nonvanishing parallel fields on the closed radial interval. -/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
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

-- No normal chart, radius, coefficient or parallel field is supplied by this consumer.
-- Both endpoints and all nonzero initial model spinors are included.
example (a x₀ : M) (hx₀ : x₀ ∈ c.cover a) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let κ := extChartAt I x₀
    let γ : (E4 × E4) → ℝ → M := fun p t =>
      TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
        (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
    ∃ Ω : Set (E4 × E4), IsOpen Ω ∧ (κ x₀, 0) ∈ Ω ∧
      ∀ p ∈ Ω, ∀ v : S, v ≠ 0 → ∃ Z : ∀ t : ℝ, s.spinorCore.Fiber (γ p t),
        Z 0 = (s.spinorConnectionChart x₀).symmL ℝ (γ p 0) v ∧
        MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
          (fun t => (⟨γ p t, Z t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          s.spinConnection.derivAlongWithin (γ p) Z (Icc 0 1) t = 0 ∧ Z t ≠ 0 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  let κ := extChartAt I x₀
  let γ : (E4 × E4) → ℝ → M := fun p t =>
    TauCeti.Manifold.riemannianExp I M (κ.symm p.1)
      (((metricCoframe c a (κ.symm p.1)).toContinuousLinearEquiv s.metric).symm (t • p.2))
  obtain ⟨ρ, hρ, U, -, hcharts⟩ := exists_framed_diagonalExponential_charts c
  obtain ⟨χ, hs, -, hf, hχ, -, -, -, -, -⟩ := hcharts a
  obtain ⟨Ω, hΩ, hxΩ, -, -, -, -, Φ, -, hinit, -, -, hlift, hpar, hpair, -⟩ :=
    exists_framed_radial_spinor_fundamental c hρ a x₀ hx₀ χ hs hf hχ
  refine ⟨Ω, hΩ, hxΩ, ?_⟩
  intro p hp v hv
  let Z (t : ℝ) : s.spinorCore.Fiber (γ p t) :=
    (s.spinorConnectionChart x₀).symmL ℝ (γ p t) (Φ p t v)
  have hZd : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ p t, Z t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
      (Ioo (-1 : ℝ) 2) := by
    have hpath : ContDiff ℝ ∞ (fun t : ℝ => ((p, t), v)) :=
      (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
    intro t ht
    exact ((hlift.comp hpath.contMDiff.contMDiffOn
      (fun r hr => ⟨⟨hp, hr⟩, mem_univ v⟩)) t ht).mdifferentiableWithinAt (by simp)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨Z, ?_, hZd.mono hsub, ?_⟩
  · change (s.spinorConnectionChart x₀).symmL ℝ (γ p 0) (Φ p 0 v) = _
    rw [hinit p hp, ContinuousLinearMap.id_apply]
  · intro t ht
    refine ⟨s.spinConnection.derivAlongWithin_eq_zero_mono (hZd t (hsub ht))
      hsub (hpar p hp v t (hsub ht)), ?_⟩
    intro hz
    have h := hpair p hp v v t (hsub ht)
    change s.spinorHermitianFiber (γ p t) (Z t) (Z t) = spinorHermitian v v at h
    rw [hz, map_zero] at h
    have hpos := spinorHermitian_pos v hv
    rw [← h, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos

end Smoothability.SpinSpinCCompatibility
