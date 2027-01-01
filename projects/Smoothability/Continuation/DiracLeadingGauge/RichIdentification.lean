import Continuation.DiracLeadingAmplitude.All
import Continuation.DiracLeadingGauge.WeightedComparison
import Continuation.DiracLeadingGauge.RichAmplitude
import Continuation.DiracLeadingGauge.NativeGauge
import Continuation.DiracRadialDensity.ActualRadial

/-! Identification of the same original leading coefficient with the actual
density-weighted amplitude with the full original parallel-transport laws. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open Smoothability.PositiveCliffordQuaternionic
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

private local instance consumerAmplitudeAdd (x : M) :
    IsTopologicalAddGroup (s.spinorCore.Fiber x) := inferInstanceAs (IsTopologicalAddGroup S)
private local instance consumerAmplitudeSMul (x : M) :
    ContinuousSMul ℝ (s.spinorCore.Fiber x) := inferInstanceAs (ContinuousSMul ℝ S)
private local instance consumerAmplitudeBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerAmplitudeVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerAmplitudeSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

private local instance identificationBorel : MeasurableSpace M := borel M
private local instance identificationBorelSpace : BorelSpace M := ⟨rfl⟩

/-- A normalized original leading coefficient satisfying the Gaussian transport law
has the exact germ of the original density-weighted radial amplitude at every center.
The supplied coefficient family is retained unchanged. -/
theorem exists_density_weighted_leading_curvature_gauge :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ ρ₀ : ℝ, (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ₀))) →
    ∀ W₀ : Set (M × M), IsOpen W₀ → (∀ x, (x, x) ∈ W₀) →
    ∀ B : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ x, B (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) →
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, B (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W₀} →
      (∀ q ∈ W₀, ∀ v : s.spinorCore.Fiber q.1,
        s.spinConnection (fun y => B (q.1, y) v) q.2
          (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ₀))) q.2) +
        ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ₀))) q.2 - 4) / 2) •
          B q v = 0) →
    ∃ ρ > 0, ∃ U : TopologicalSpace.Opens (M × M),
      ∃ χ : M → OpenPartialHomeomorph (M × E4) (M × M),
        (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) ∧
        (∀ a, (χ a).target = (U : Set (M × M)) ∩ ((c.cover a : Set M) ×ˢ univ)) ∧
        (∀ a p, χ a p = (p.1, riemannianExp I M p.1
          (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) ∧
        (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) ∧
        (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) ∧
        (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) ∧
        (∀ x : M, riemannianExp I M x '' Metric.ball 0 (8 * ρ) = {y | (x, y) ∈ U}) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : M × M => normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)) q.2) U ∧
        let γ : (M × M) → ℝ → M := fun q t =>
          riemannianExp I M q.1 (t • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
        ∃ J : M × M → ℝ,
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ J U ∧ (∀ q ∈ U, 0 < J q) ∧
          (∀ x, J (x, x) = 1) ∧
          (∀ a q, q ∈ (χ a).target → J q = framedExponentialDensity c a ((χ a).symm q)) ∧
          ∃ W : Set (M × M), IsOpen W ∧ (∀ x, (x, x) ∈ W) ∧ W ⊆ U ∧
            (∀ q ∈ W, γ q 0 = q.1 ∧ γ q 1 = q.2) ∧
            (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1,
              (q.1, riemannianExp I M q.1
                (r • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)) ∈ W) ∧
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
                  (mgradient I
                    (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) = 0) ∧
              (∀ q ∈ W, ∀ u : s.spinorCore.Fiber q.1,
                R q (s.spinorQuaternionicFiber q.1 u) =
                  s.spinorQuaternionicFiber q.2 (R q u)) ∧
              let A := fun q => (Real.sqrt (J q))⁻¹ • R q
              (∀ x, A (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
              (∀ q ∈ W, (A q).IsInvertible) ∧
              ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
                  (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
                    {z | (z.1.proj, z.2) ∈ W} ∧
              ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) (I.prod 𝓘(ℝ, S)) ∞
                (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber =>
                  (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ :
                    Bundle.TotalSpace S s.spinorCore.Fiber)) {z | (z.1, z.2.proj) ∈ W} ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
                s.spinConnection (fun y => A (q.1, y) v) q.2
                    (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
                  ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
                    q.2 - 4) / 2) • A q v = 0) ∧
              (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, v ≠ 0 → A q v ≠ 0) ∧
              (∀ p, ∀ᶠ y in 𝓝 p, B (p, y) = A (p, y)) ∧
              ∀ p : M,
      let e := s.spinorConnectionChart p
      let f := riemannianExp I M p
      ∃ P : TangentSpace I p → S ≃L[ℝ] S,
        (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 0]
          (fun v => (e.continuousLinearMapAt ℝ (f v)).comp
            (((R (p, f v)).restrictScalars ℝ).comp (e.symmL ℝ p))) ∧
        ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 ∧
        P 0 = ContinuousLinearEquiv.refl ℝ S ∧
        (∀ᶠ v in 𝓝 0,
          gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v v = 0) ∧
        gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P 0 = 0 ∧
        (∀ X Y : TangentSpace I p, ∀ u : S,
          fderiv ℝ (gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P)
            0 X Y u = (1 / 2 : ℝ) • e.continuousLinearMapAt ℝ p
              (s.spinConnection.curvatureTensor p X Y (e.symmL ℝ p u))) ∧
        (∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ X : TangentSpace I p, ∃ D : S →L[ℂ] S,
          D.restrictScalars ℝ =
            gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v X ∧
          (∀ u, D (quaternionic u) = quaternionic (D u)) ∧
          (∀ u w, spinorHermitian (D u) w + spinorHermitian u (D w) = 0) ∧
          Matrix.trace (LinearMap.toMatrix' D.toLinearMap) = 0 ∧
          Matrix.trace (chirality * LinearMap.toMatrix' D.toLinearMap) = 0) ∧
        ∀ᶠ v in 𝓝 (0 : TangentSpace I p), ∀ u : S,
          (P v).symm (e.continuousLinearMapAt ℝ (f v) (B (p, f v) (e.symmL ℝ p u))) =
            (Real.sqrt (J (p, f v)))⁻¹ • u := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ₀ hn₀ W₀ hW₀ hdiag₀ B hBdiag hBact hBpde
  obtain ⟨ρ, hρ, U, -, hn, hi, hphase, -, -, hcharts⟩ :=
    exists_normal_density_phase_volume_radial_charts c
  choose χ hs ht hf hχ hχi hmargin hb hcenter hdom hpos hJ hJ0 hvol hrad htime using hcharts
  obtain ⟨J, hJsm, hJpos, hJdiag, hJchart, W, hW, hdiag, hWU, hends, hstable,
      R, hRdiag, hRinv, hRherm, hRact, hRiact, hRplus, hRminus, htime, hRrad, hQ,
      hAdiag, hAinv, hAact, hAiact, hApde⟩ :=
    exists_normalized_radial_spinor_amplitude_with_transport c hρ U χ hs ht hf hχ hχi
      (fun q _ => hn q.1)
  have hBgerm : ∀ p, ∀ᶠ y in 𝓝 p, B (p, y) = (Real.sqrt (J (p, y)))⁻¹ • R (p, y) := by
    intro p
    have hsection {D : Set (M × M)} (hD : IsOpen D) (hp : (p, p) ∈ D)
        (T : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
        (hT : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, T (z.1.proj, z.2) z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ D}) (v : s.spinorCore.Fiber p) :
        ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
          (fun y => (⟨y, T (p, y) v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p := by
      have hopen : IsOpen {z : Bundle.TotalSpace S s.spinorCore.Fiber × M |
          (z.1.proj, z.2) ∈ D} := hD.preimage
        (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
          continuous_snd)
      have hz : ((⟨p, v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber), p) ∈
          {z : Bundle.TotalSpace S s.spinorCore.Fiber × M | (z.1.proj, z.2) ∈ D} := hp
      exact (hT.contMDiffAt (hopen.mem_nhds hz)).comp p
        (contMDiffAt_const.prodMk contMDiffAt_id)
    apply s.spinor_leading_eq_inv_sqrt_parallel p (hn₀ p) (hn p)
      (fun y => B (p, y)) (fun y => R (p, y))
      (hsection hW₀ (hdiag₀ p) B hBact) (hsection hW (hdiag p) R hRact)
      (hBdiag p) (hRdiag p) (fun y => J (p, y))
      ((hJsm.contMDiffAt (U.isOpen.mem_nhds (hWU (hdiag p)))).comp p
        (contMDiffAt_const.prodMk contMDiffAt_id)) (hJdiag p)
    · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (U.isOpen.mem_nhds (hWU (hdiag p)))] with y hy
      have htarget : (p, y) ∈ (χ p).target := by
        rw [ht p]
        exact ⟨hy, c.mem_cover p, mem_univ y⟩
      exact mvfderiv_normal_density_radial_of_chart_eq c p ρ (χ p) (hs p) (hf p)
        (hχ p) (hχi p) J (hJchart p) (p, y) htarget (hn p)
    · intro v
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW₀.mem_nhds (hdiag₀ p))] with y hy
      exact hBpde (p, y) hy v
    · intro v
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW.mem_nhds (hdiag p))] with y hy
      exact hRrad (p, y) hy v
  refine ⟨ρ, hρ, U, χ, hs, ht, hf, hχ, hχi, hn, hi, hphase,
    J, hJsm, hJpos, hJdiag, hJchart, W, hW, hdiag, hWU, hends, hstable,
    R, hRdiag, hRinv, hRherm, hRact, hRiact, hRplus, hRminus, htime, hRrad, hQ,
    hAdiag, hAinv, hAact, hAiact, hApde, ?_, hBgerm, ?_⟩
  · intro q hq v hv
    simpa only [map_zero] using (hAinv q hq).injective.ne hv
  · intro p
    let Wp : Set M := {y | (p, y) ∈ W}
    have hWp : IsOpen Wp := hW.preimage (continuous_const.prodMk continuous_id)
    have hR (u : s.spinorCore.Fiber p) :
        ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
          (fun y => (⟨y, R (p, y) u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) Wp :=
      hRact.comp
        ((contMDiff_const (c := (⟨p, u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))).prodMk
          contMDiff_id).contMDiffOn (fun y hy => hy)
    exact s.exists_leading_spinor_curvature_gauge p (hn p) hWp (hdiag p)
      (fun y => R (p, y)) (hRdiag p) hR (fun y hy u => hRrad (p, y) hy u)
      (fun y hy => hRherm (p, y) hy) (fun y hy => hQ (p, y) hy)
      (fun y => J (p, y)) (fun y => B (p, y)) (hBgerm p)

end Smoothability.SpinSpinCCompatibility
