import Continuation.DiracRadialEquation.RadialEndpoint

/-! The original phase-gradient derivative of a section is its actual radial curve derivative. -/

noncomputable section
open Bundle Set Function IndexTheory.Index
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)

private local instance radialSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance radialSpinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance radialSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance radialSpinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance radialSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- At unit radial time, the covariant curve derivative is the original phase-gradient derivative.
The diagonal is included, and the parameter set is any uniquely differentiable set at one. -/
theorem spinConnection_derivAlongWithin_normal_radial_section :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (x y : M) (U : Set (TangentSpace I x)),
      TauCeti.Manifold.IsNormalDomain I M x U →
      y ∈ TauCeti.Manifold.riemannianExp I M x '' U →
      ∀ σ : ∀ z : M, s.spinorCore.Fiber z,
      MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun z => (⟨z, σ z⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) y →
      ∀ {J : Set ℝ}, UniqueDiffWithinAt ℝ J 1 →
      let γ := fun t : ℝ => TauCeti.Manifold.riemannianExp I M x
        (t • TauCeti.Manifold.riemannianLog I M x U y)
      s.spinConnection.derivAlongWithin γ (fun t => σ (γ t)) J 1 =
        s.spinConnection σ y (TauCeti.Manifold.mgradient I (normalPhase (I := I) x U) y) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro x y U hn hi σ hσ J hJ
  let γ := fun t : ℝ => TauCeti.Manifold.riemannianExp I M x
    (t • TauCeti.Manifold.riemannianLog I M x U y)
  have hend : γ 1 = y := by
    simpa only [γ, one_smul] using hn.riemannianExp_riemannianLog hi
  have hv := hn.riemannianLog_mem hi
  have hline : ContDiff ℝ ∞ (fun t : ℝ => t •
      TauCeti.Manifold.riemannianLog I M x U y) := contDiff_id.smul contDiff_const
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I x) I ∞
      (TauCeti.Manifold.riemannianExp I M x)
      ((1 : ℝ) • TauCeti.Manifold.riemannianLog I M x U y) := by
    simpa only [one_smul] using
      TauCeti.Manifold.contMDiffAt_riemannianExp (hn.subset_expDomain hv)
  have hγAt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 1 := by
    have h := hexp.comp 1 (hline.contMDiff.contMDiffAt)
    simpa only [γ, Function.comp_def, one_smul] using h.mdifferentiableAt (by simp)
  have hσ' : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun z => (⟨z, σ z⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (γ 1) := by
    rw [hend]
    exact hσ
  change s.spinConnection.derivAlongWithin γ (fun t => σ (γ t)) J 1 = _
  rw [s.spinConnection.derivAlongWithin_section hγAt.mdifferentiableWithinAt hσ',
    mfderivWithin_eq_mfderiv hJ.uniqueMDiffWithinAt hγAt]
  have hcanonical : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm (1 : ℝ) =
      (1 : ℝ) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hcanonical, ← TauCeti.Manifold.curveVelocity_apply]
  have hg := mgradient_normalPhase_radial hn
    (TauCeti.Manifold.riemannianLog I M x U y)
    (t := 1) (by simpa only [one_smul] using hv)
  change TauCeti.Manifold.mgradient I (normalPhase (I := I) x U) (γ 1) =
    (1 : ℝ) • TauCeti.Manifold.curveVelocity I γ 1 at hg
  rw [one_smul] at hg
  rw [← hg, hend]

end Smoothability.TangentSpinLift
