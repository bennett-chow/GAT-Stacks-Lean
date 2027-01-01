import Continuation.DiracRadialGluing.All
import Continuation.DiracRadialDensity.ActualRadial

/-! One actual metric producer supplies the retained phase charts and global radial transport. -/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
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
-- No radius, normal chart, parallel field or transport map is supplied as a premise.
example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∃ ρ > 0,
      let γ : (M × M) → ℝ → M := fun q t =>
        TauCeti.Manifold.riemannianExp I M q.1
          (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
      ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
          (fun q => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) W ∧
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
  obtain ⟨ρ, hρ, U, -, hn, -, hphase, -, -, hcharts⟩ :=
    exists_normal_density_phase_volume_radial_charts c
  choose χ hs ht hf hχ hχi hmargin hb hcenter hdom hpos hJ hJ₀ hvol hrad hrad' using hcharts
  obtain ⟨W, hW, hdiagW, htargets, hends, hstable, T, hinit, hinv, htime, hpar,
      hherm, hact, hiact, hscale⟩ :=
    exists_contMDiffOn_radial_spinor_transport c hρ χ hs hf hb
      (fun a q _ => hn q.1) hχ hχi
  have hWU : W ⊆ (U : Set (M × M)) := by
    intro q hq
    obtain ⟨a, ha⟩ := mem_iUnion.mp (htargets hq)
    rw [ht a] at ha
    exact ha.1
  exact ⟨ρ, hρ, W, hW, hdiagW, hphase.mono hWU, hends, hstable, T, hinit, hinv,
    htime, hpar, hherm, hact, hiact, hscale⟩

end Smoothability.SpinSpinCCompatibility
