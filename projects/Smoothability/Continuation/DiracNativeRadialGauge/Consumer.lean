import Continuation.DiracNativeRadialGauge.All

/-! The same original endpoint transport retains all its laws and gains a radial gauge. -/
noncomputable section
open Bundle Set Function Filter IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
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
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

example :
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
          (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
            s.spinConnection (fun y => R (q.1, y) v) q.2
              (TauCeti.Manifold.mgradient I
                (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) = 0) ∧
          ∀ a : M,
      let e := s.spinorConnectionChart a
      let f := riemannianExp I M a
      ∃ P : TangentSpace I a → S ≃L[ℝ] S,
        (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 0]
          (fun v => (e.continuousLinearMapAt ℝ (f v)).comp
            (((R (a, f v)).restrictScalars ℝ).comp (e.symmL ℝ a))) ∧
        ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 ∧
        P 0 = ContinuousLinearEquiv.refl ℝ S ∧
        (∀ᶠ v in 𝓝 0,
          gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v v = 0) ∧
        gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P 0 = 0 ∧
        ∀ X Y : TangentSpace I a, ∀ u : S,
          fderiv ℝ (gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P)
            0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ a
              (s.spinConnection.curvatureTensor a X Y (e.symmL ℝ a u)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ χ hs hf hb hn hχ hχi
  obtain ⟨W, hW, hdiag, htargets, hends, hstable, R, hR₀, hinv, hherm, hact,
      hiact, hplus, hminus, htime, hrad⟩ :=
    exists_radial_spinor_endpoint_transport c hρ χ hs hf hb hn hχ hχi
  refine ⟨W, hW, hdiag, htargets, hends, hstable, R, hR₀, hinv, hherm,
    hact, hiact, hplus, hminus, htime, hrad, ?_⟩
  intro a
  have hnormal : IsNormalDomain I M a (Metric.ball 0 (8 * ρ)) := by
    obtain ⟨b, hab⟩ := mem_iUnion.mp (htargets (hdiag a))
    exact hn b (a, a) hab
  let Wa : Set M := {y | (a, y) ∈ W}
  have hWa : IsOpen Wa := hW.preimage (continuous_const.prodMk continuous_id)
  have hR (u : s.spinorCore.Fiber a) :
      ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R (a, y) u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) Wa := by
    exact hact.comp
      ((contMDiff_const (c := (⟨a, u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))).prodMk
        contMDiff_id).contMDiffOn (fun y hy => hy)
  exact s.exists_radial_gauge_of_spinor_transport a hnormal hWa (hdiag a)
    (fun y => R (a, y)) (hR₀ a) hR (fun y hy u => hrad (a, y) hy u)

end Smoothability.SpinSpinCCompatibility
