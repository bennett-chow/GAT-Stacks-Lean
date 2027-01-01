import Continuation.DiracParallelInput.All
import Continuation.DiracRadialEquation.All
import Continuation.DiracRadialDensity.ActualRadial

/-! The produced original radial transport differentiates arbitrary varying input vectors. -/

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

private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorNormSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)
private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
-- The normal geometry is produced internally, and one retained radius supplies the phase and PDE.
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
        (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, (q.1, γ q r) ∈ W) ∧
        ∃ R : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
          (∀ x, R (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
          (∀ q ∈ W, (R q).IsInvertible) ∧
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, v ≠ 0 → R q v ≠ 0) ∧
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
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
            s.spinConnection (fun y => R (q.1, y) v) q.2
              (TauCeti.Manifold.mgradient I
                (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) = 0) ∧
          ∀ q ∈ W, ∀ a : ℝ → s.spinorCore.Fiber q.1,
            DifferentiableOn ℝ a (Icc 0 1) →
            MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
              (fun t => (⟨γ q t, R (q.1, γ q t) (a t)⟩ :
                Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              s.spinConnection.derivAlongWithin (γ q) (fun r => R (q.1, γ q r) (a r))
                (Icc 0 1) t = R (q.1, γ q t) (derivWithin a (Icc 0 1) t)) ∧
            ∀ j : ℝ → ℝ, DifferentiableOn ℝ j (Icc 0 1) →
              (∀ t ∈ Icc (0 : ℝ) 1, 0 < j t) →
              MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
                (fun t => (⟨γ q t, (Real.sqrt (j t))⁻¹ • R (q.1, γ q t) (a t)⟩ :
                  Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) ∧
              ∀ t ∈ Icc (0 : ℝ) 1,
                j t • s.spinConnection.derivAlongWithin (γ q)
                    (fun r => (Real.sqrt (j r))⁻¹ • R (q.1, γ q r) (a r)) (Icc 0 1) t +
                  (derivWithin j (Icc 0 1) t / 2) •
                    ((Real.sqrt (j t))⁻¹ • R (q.1, γ q t) (a t)) =
                  Real.sqrt (j t) • R (q.1, γ q t) (derivWithin a (Icc 0 1) t) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  obtain ⟨ρ, hρ, U, -, hn, -, hphase, -, -, hcharts⟩ :=
    exists_normal_density_phase_volume_radial_charts c
  choose χ hs ht hf hχ hχi hmargin hb hcenter hdom hpos hJ hJ₀ hvol hrad hrad' using hcharts
  obtain ⟨W, hW, hdiag, htargets, hends, hstable, R, hRdiag, hinv, hherm,
      hact, hiact, hposR, hnegR, hpath, hpde⟩ :=
    exists_radial_spinor_endpoint_transport c hρ χ hs hf hb
      (fun a q _ => hn q.1) hχ hχi
  have hWU : W ⊆ (U : Set (M × M)) := by
    intro q hq
    obtain ⟨a, ha⟩ := mem_iUnion.mp (htargets hq)
    rw [ht a] at ha
    exact ha.1
  refine ⟨ρ, hρ, W, hW, hdiag, hphase.mono hWU, hends, hstable, R, hRdiag, hinv,
    ?_, hherm, hact, hiact, hposR, hnegR, hpath, hpde, ?_⟩
  · intro q hq v hv
    simpa only [map_zero] using (hinv q hq).injective.ne hv
  · intro q hq a ha
    let γ : ℝ → M := fun t => TauCeti.Manifold.riemannianExp I M q.1
      (t • TauCeti.Manifold.riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
    let T (t : ℝ) : s.spinorCore.Fiber q.1 →L[ℝ] s.spinorCore.Fiber (γ t) :=
      (R (q.1, γ t)).restrictScalars ℝ
    have hT (v : s.spinorCore.Fiber q.1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
          (fun r => (⟨γ r, T r v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) t :=
      ((hpath q hq v).1.mdifferentiableOn (by simp)) t ht
    have hpar (v : s.spinorCore.Fiber q.1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        s.spinConnection.derivAlongWithin γ (fun r => T r v) (Icc 0 1) t = 0 :=
      (hpath q hq v).2 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact CovariantDerivative.mdifferentiableWithinAt_linear_family_apply
        (fun v => hT v t ht) (ha t ht)
    · intro t ht
      exact s.spinConnection.derivAlongWithin_parallel_family_apply
        (fun v => hT v t ht) (fun v => hpar v t ht) (ha t ht)
    · intro j hj hpos
      refine ⟨?_, ?_⟩
      · intro t ht
        have hw : DifferentiableWithinAt ℝ (fun r => (Real.sqrt (j r))⁻¹) (Icc 0 1) t :=
          ((Real.hasDerivAt_sqrt (hpos t ht).ne').differentiableAt.comp_differentiableWithinAt
            t (hj t ht)).inv (Real.sqrt_pos.mpr (hpos t ht)).ne'
        have hh := CovariantDerivative.mdifferentiableWithinAt_linear_family_apply
          (fun v => hT v t ht) (hw.smul (ha t ht))
        change MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
          (fun r => (⟨γ r, T r ((Real.sqrt (j r))⁻¹ • a r)⟩ :
            Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc 0 1) t at hh
        simpa only [map_smul, T, γ] using! hh
      · intro t ht
        exact s.spinConnection.derivAlongWithin_parallel_family_inv_sqrt
          (fun v => hT v t ht) (fun v => hpar v t ht) (ha t ht) (hj t ht)
          (hpos t ht) (uniqueDiffOn_Icc_zero_one t ht)

end Smoothability.SpinSpinCCompatibility
