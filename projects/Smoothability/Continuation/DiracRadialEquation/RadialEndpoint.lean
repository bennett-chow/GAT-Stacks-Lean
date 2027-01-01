import Continuation.DiracAlongCurve.SpinorConnectionForm
import Continuation.DiracNormalPhase.Radial

/-! # The original radial covariant equation for endpoint fields -/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)

private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- A differentiable endpoint field agreeing with its original radial parallel field has zero
covariant derivative in the gradient of the same normal phase. The diagonal is included. -/
theorem covariantDerivative_radial_endpoint_eq_zero :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ U : (x : M) → Set (TangentSpace I x), ∀ {W : Set (M × M)}, IsOpen W →
      (∀ q ∈ W, TauCeti.Manifold.IsNormalDomain I M q.1 (U q.1)) →
      (∀ q ∈ W, q.2 ∈ TauCeti.Manifold.riemannianExp I M q.1 '' U q.1) →
      let γ : (M × M) → ℝ → M := fun q t =>
        TauCeti.Manifold.riemannianExp I M q.1
          (t • TauCeti.Manifold.riemannianLog I M q.1 (U q.1) q.2)
      ∀ T : ∀ (q : M × M) (t : ℝ),
          s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber (γ q t),
        (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1, ∀ t ∈ Icc (0 : ℝ) 1,
          s.spinConnection.derivAlongWithin (γ q) (fun r => T q r v)
            (Icc (0 : ℝ) 1) t = 0) →
        MDifferentiableOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S))
          (fun z : Bundle.TotalSpace S s.spinorCore.Fiber × M =>
            (⟨z.2, T (z.1.proj, z.2) 1 z.1.2⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
              {z | (z.1.proj, z.2) ∈ W} →
        (∀ q ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, T (q.1, γ q r) 1 = T q r) →
        ∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
          s.spinConnection (fun y => T (q.1, y) 1 v) q.2
            (TauCeti.Manifold.mgradient I
              (normalPhase (I := I) q.1 (U q.1)) q.2) = 0 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro U W hW hn hi T hpar hact hscale q hq v
  let γ : (M × M) → ℝ → M := fun p t => TauCeti.Manifold.riemannianExp I M p.1
    (t • TauCeti.Manifold.riemannianLog I M p.1 (U p.1) p.2)
  let σ : ∀ y : M, s.spinorCore.Fiber y := fun y => T (q.1, y) 1 v
  let D : Set M := {y | (q.1, y) ∈ W}
  have hD : IsOpen D := hW.preimage (continuous_const.prodMk continuous_id)
  have hι : ContMDiff I ((I.prod 𝓘(ℝ, S)).prod I) ∞
      (fun y : M => ((⟨q.1, v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber), y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hσ : MDifferentiableOn I (I.prod 𝓘(ℝ, S))
      (fun y => (⟨y, σ y⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) D :=
    hact.comp (hι.mdifferentiable (by simp)).mdifferentiableOn (fun y hy => hy)
  have hσAt := hσ.mdifferentiableAt (hD.mem_nhds hq)
  have hend : γ q 1 = q.2 := by
    simpa only [γ, one_smul] using (hn q hq).riemannianExp_riemannianLog (hi q hq)
  have hunit : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv := (hn q hq).riemannianLog_mem (hi q hq)
  have hline : ContDiff ℝ ∞ (fun t : ℝ => t •
      TauCeti.Manifold.riemannianLog I M q.1 (U q.1) q.2) :=
    contDiff_id.smul contDiff_const
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I q.1) I ∞
      (TauCeti.Manifold.riemannianExp I M q.1)
      ((1 : ℝ) • TauCeti.Manifold.riemannianLog I M q.1 (U q.1) q.2) := by
    simpa only [one_smul] using
      TauCeti.Manifold.contMDiffAt_riemannianExp ((hn q hq).subset_expDomain hv)
  have hγAt : MDifferentiableAt 𝓘(ℝ, ℝ) I (γ q) 1 := by
    have h := hexp.comp 1 (hline.contMDiff.contMDiffAt)
    simpa only [γ, Function.comp_def, one_smul] using h.mdifferentiableAt (by simp)
  have hEq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : σ (γ q r) = T q r v :=
    congrArg (fun A : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber (γ q r) => A v)
      (hscale q hq r hr)
  have hpull : s.spinConnection.derivAlongWithin (γ q) (fun r => σ (γ q r))
      (Icc 0 1) 1 = 0 :=
    (s.spinConnection.derivAlongWithin_congr hEq (hEq 1 hunit)).trans (hpar q hq v 1 hunit)
  have hσ' : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => (⟨y, σ y⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (γ q 1) := by
    rw [hend]
    exact hσAt
  rw [s.spinConnection.derivAlongWithin_section hγAt.mdifferentiableWithinAt hσ',
    mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one 1 hunit).uniqueMDiffWithinAt hγAt]
      at hpull
  have hcanonical : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm (1 : ℝ) =
      (1 : ℝ) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hcanonical, ← TauCeti.Manifold.curveVelocity_apply] at hpull
  have hg := mgradient_normalPhase_radial (hn q hq)
    (TauCeti.Manifold.riemannianLog I M q.1 (U q.1) q.2)
    (t := 1) (by simpa only [one_smul] using hv)
  change TauCeti.Manifold.mgradient I
    (normalPhase (I := I) q.1 (U q.1)) (γ q 1) =
      (1 : ℝ) • TauCeti.Manifold.curveVelocity I (γ q) 1 at hg
  rw [one_smul] at hg
  rw [← hg, hend] at hpull
  exact hpull

end Smoothability.TangentSpinLift
