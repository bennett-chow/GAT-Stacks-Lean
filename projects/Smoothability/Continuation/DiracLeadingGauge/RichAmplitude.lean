import Continuation.DiracLeadingAmplitude.DensityRadial
import Continuation.DiracLeadingAmplitude.WeightedConnection
import Continuation.DiracLeadingAmplitude.ScalarInverse
import Continuation.DiracRadialEquation.EndpointTransport
import Continuation.DiracQuaternionicTransport.ParallelQuaternionic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-! The original density-weighted amplitude with its full native parallel-transport laws. -/

noncomputable section

open Bundle Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

private local instance amplitudeSpinorAdd (x : M) :
    IsTopologicalAddGroup (s.spinorCore.Fiber x) := inferInstanceAs (IsTopologicalAddGroup S)
private local instance amplitudeSpinorSMul (x : M) :
    ContinuousSMul ℝ (s.spinorCore.Fiber x) := inferInstanceAs (ContinuousSMul ℝ S)
private local instance amplitudeSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance amplitudeSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance amplitudeSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The same original normal charts yield the leading density-weighted spinor amplitude,
retaining the full original parallel transport.
The retained transport preserves both native chiral sectors; its literal reciprocal-density
multiple is normalized on the diagonal, invertible, smooth in both actions, and solves
the original first-order radial transport equation. -/
theorem exists_normalized_radial_spinor_amplitude_with_transport :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ {ρ : ℝ}, 0 < ρ →
    ∀ (U : TopologicalSpace.Opens (M × M))
      (χ : M → OpenPartialHomeomorph (M × E4) (M × M)),
      (∀ a, (χ a).source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ)) →
      (∀ a, (χ a).target = (U : Set (M × M)) ∩ ((c.cover a : Set M) ×ˢ univ)) →
      (∀ a p, χ a p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ a, ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ (χ a) (χ a).source) →
      (∀ a, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ (χ a).symm (χ a).target) →
      (∀ q ∈ U, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ))) →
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
            ∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
              s.spinConnection (fun y => A (q.1, y) v) q.2
                  (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) +
                ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
                  q.2 - 4) / 2) • A q v = 0 := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ hρ U χ hs ht hf hχ hχi hn
  let γ : (M × M) → ℝ → M := fun q t =>
    riemannianExp I M q.1 (t • riemannianLog I M q.1 (Metric.ball 0 (8 * ρ)) q.2)
  obtain ⟨J, hJsm, hJpos, hJcenter, hJchart⟩ :=
    exists_normalized_normal_density c hρ U χ hs ht hf hχ hχi hn
  have htarget (a : M) : (χ a).target ⊆ U := by rw [ht]; exact inter_subset_left
  have hb (a : M) (q : M × M) (hq : q ∈ (χ a).target) : ((χ a).symm q).1 = q.1 := by
    have h := congrArg Prod.fst ((χ a).right_inv hq)
    rwa [hf] at h
  obtain ⟨W, hW, hdiag, hWtarget, hends, hstable, R, hRdiag, hRinv, hRherm, hRact, hRiact,
      hRplus, hRminus, htime, hRrad⟩ :=
    exists_radial_spinor_endpoint_transport c hρ χ hs hf hb
      (fun a q hq => hn q (htarget a hq)) hχ hχi
  have hQ (q : M × M) (hq : q ∈ W) (u : s.spinorCore.Fiber q.1) :
      R q (s.spinorQuaternionicFiber q.1 u) = s.spinorQuaternionicFiber q.2 (R q u) := by
    have hstart : γ q 0 = q.1 := (hends q hq).1
    have hfinish : γ q 1 = q.2 := (hends q hq).2
    have hi (v : s.spinorCore.Fiber q.1) :
        R (q.1, γ q 0) (s.spinorQuaternionicFiber q.1 v) =
          s.spinorQuaternionicFiber (γ q 0) (R (q.1, γ q 0) v) := by
      rw [hstart, hRdiag q.1]
      rfl
    have h := s.spinor_parallel_family_quaternionic
      (fun t v => R (q.1, γ q t) v) (convex_Icc (0 : ℝ) 1)
      (fun v => (htime q hq v).1.mdifferentiableOn (by simp))
      (fun v => (htime q hq v).2) (by norm_num : (0 : ℝ) ∈ Icc 0 1) hi
      1 (by norm_num) u
    change R (q.1, γ q 1) (s.spinorQuaternionicFiber q.1 u) =
      s.spinorQuaternionicFiber (γ q 1) (R (q.1, γ q 1) u) at h
    rw [hfinish] at h
    exact h
  have hWU : W ⊆ U := by
    intro q hq
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hWtarget hq)
    exact htarget a ha
  let b : M × M → ℝ := fun q => (Real.sqrt (J q))⁻¹
  let A (q : M × M) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2 := b q • R q
  have hbpos (q : M × M) (hq : q ∈ U) : 0 < b q :=
    inv_pos.mpr (Real.sqrt_pos.mpr (hJpos q hq))
  have hroot : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun q => Real.sqrt (J q)) U := by
    intro q hq
    exact (Real.contDiffAt_sqrt (hJpos q hq).ne').contMDiffAt.comp_contMDiffWithinAt
      q (hJsm q hq)
  have hbsm : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ b U :=
    hroot.inv₀ (fun q hq => (Real.sqrt_pos.mpr (hJpos q hq)).ne')
  have hbism : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun q => (b q)⁻¹) U :=
    hbsm.inv₀ (fun q hq => (hbpos q hq).ne')
  have hproj : ContMDiff (I.prod 𝓘(ℝ, S)) I ∞
      (Bundle.TotalSpace.proj : Bundle.TotalSpace S s.spinorCore.Fiber → M) :=
    contMDiff_proj s.spinorCore.Fiber
  have hAinv (q : M × M) (hq : q ∈ W) : (A q).IsInvertible :=
    (hRinv q hq).real_smul (hbpos q (hWU hq)).ne'
  have hinverse (q : M × M) : (A q).inverse = (b q)⁻¹ • (R q).inverse :=
    ContinuousLinearMap.inverse_real_smul (b q) (R q)
  refine ⟨J, hJsm, hJpos, fun x => (hJcenter x).2, hJchart,
    W, hW, hdiag, hWU, hends, hstable, R, hRdiag, hRinv, hRherm, hRact, hRiact,
    hRplus, hRminus, htime, hRrad, hQ, ?_, hAinv, ?_, ?_, ?_⟩
  · intro x
    change b (x, x) • R (x, x) = _
    have hbdiag : b (x, x) = 1 := by
      simp only [b, (hJcenter x).2, Real.sqrt_one, inv_one]
    rw [hbdiag]
    exact (one_smul ℝ (R (x, x))).trans (hRdiag x)
  · have hbs : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M => b (z.1.proj, z.2))
        {z | (z.1.proj, z.2) ∈ W} := hbsm.comp
      (((hproj.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hWU hz)
    exact hbs.smul_totalSpace hRact
  · have hbis : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, S))) 𝓘(ℝ, ℝ) ∞
        (fun z : M × Bundle.TotalSpace S s.spinorCore.Fiber => (b (z.1, z.2.proj))⁻¹)
        {z | (z.1, z.2.proj) ∈ W} := hbism.comp
      ((contMDiff_fst.prodMk (hproj.comp contMDiff_snd)).contMDiffOn)
      (fun _ hz => hWU hz)
    apply (hbis.smul_totalSpace hRiact).congr
    intro z hz
    change (⟨z.1, (A (z.1, z.2.proj)).inverse z.2.2⟩ :
      Bundle.TotalSpace S s.spinorCore.Fiber) = ⟨z.1, _⟩
    rw [hinverse _]
    rfl
  · intro q hq v
    let D : Set M := {y | (q.1, y) ∈ W}
    have hD : IsOpen D := hW.preimage (continuous_const.prodMk continuous_id)
    have hι : ContMDiff I ((I.prod 𝓘(ℝ, S)).prod I) ∞
        (fun y : M => ((⟨q.1, v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber), y)) :=
      contMDiff_const.prodMk contMDiff_id
    have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun y => (⟨y, R (q.1, y) v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) q.2 :=
      ((hRact.mdifferentiableOn (by simp)).comp
        (hι.mdifferentiable (by simp)).mdifferentiableOn (fun _ hy => hy)).mdifferentiableAt
          (hD.mem_nhds hq)
    have hg : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => J (q.1, y)) q.2 :=
      ((hJsm.contMDiffAt (U.isOpen.mem_nhds (hWU hq))).mdifferentiableAt (by simp)).comp q.2
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hWtarget hq)
    have hJrad := mvfderiv_normal_density_radial_of_chart_eq c a ρ (χ a) (hs a) (hf a)
      (hχ a) (hχi a) J (hJchart a) q ha (hn q (hWU hq))
    have hw := s.spinConnection.inv_sqrt_smul_apply hσ hg (hJpos q (hWU hq))
      (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2)
    rw [hRrad q hq v, smul_zero, hJrad, zero_sub] at hw
    have hfrac :
        ((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) *
          J q) / (2 * J q) =
        (laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) / 2 := by
      field_simp [(hJpos q (hWU hq)).ne']
    rw [hfrac] at hw
    change s.spinConnection (fun y => A (q.1, y) v) q.2
        (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) =
      -(((laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
        q.2 - 4) / 2) • A q v) at hw
    rw [hw]
    exact neg_add_cancel _

end Smoothability.SpinSpinCCompatibility
