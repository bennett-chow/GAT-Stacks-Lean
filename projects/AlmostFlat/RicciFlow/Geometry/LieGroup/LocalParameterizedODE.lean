/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LocalSmoothFlow
import RicciFlow.Geometry.LieGroup.ExponentialSmooth
import Mathlib.Analysis.Calculus.MeanValue

/-! # Local smooth parameter-dependent invariant ODEs

A time-dependent tangent velocity is made autonomous by adjoining the parameter
and a clock. An actual local flow supplies a smooth solution family. The frozen
parameter and clock identities are proved from their derivatives; hence the
resulting equation uses the original velocity, with no cutoff on the tube.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff Topology
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [CompleteSpace P]

private def clockField (b : ℝ × P → E) (q : G × (P × ℝ)) :
    TangentSpace (I.prod 𝓘(ℝ, P × ℝ)) q :=
  (mulInvariantVectorField (I := I) (b (q.2.2, q.2.1)) q.1, (0, 1))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space G] [I.Boundaryless]
  [FiniteDimensional ℝ P] [CompleteSpace P] in
private theorem contMDiff_clockField (b : ℝ × P → E) (hb : ContDiff ℝ ∞ b) :
    ContMDiff (I.prod 𝓘(ℝ, P × ℝ)) (I.prod 𝓘(ℝ, P × ℝ)).tangent ∞
      (fun q : G × (P × ℝ) => (⟨q, clockField (I := I) b q⟩ :
        TangentBundle (I.prod 𝓘(ℝ, P × ℝ)) (G × (P × ℝ)))) := by
  have hc : ContMDiff (I.prod 𝓘(ℝ, P × ℝ)) 𝓘(ℝ, ℝ × P) ∞
      (fun q : G × (P × ℝ) => (q.2.2, q.2.1)) :=
    (contDiff_snd.contMDiff.comp contMDiff_snd).prodMk_space
      (contDiff_fst.contMDiff.comp contMDiff_snd)
  have hg := (contMDiff_mulInvariantVectorField_joint (I := I) (G := G)).comp
    (contMDiff_fst.prodMk (hb.contMDiff.comp hc))
  have hq : ContMDiff (I.prod 𝓘(ℝ, P × ℝ)) (𝓘(ℝ, P × ℝ)).tangent ∞
      (fun q : G × (P × ℝ) => (⟨q.2, (0, 1)⟩ :
        TangentBundle 𝓘(ℝ, P × ℝ) (P × ℝ))) := by
    have hh : ContMDiff (I.prod 𝓘(ℝ, P × ℝ))
        ((𝓘(ℝ, P × ℝ)).prod 𝓘(ℝ, P × ℝ)) ∞
        (fun q : G × (P × ℝ) => (q.2, ((0 : P), (1 : ℝ)))) :=
      contMDiff_snd.prodMk contMDiff_const
    rw [chartedSpaceSelf_prod] at hh
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, P × ℝ))).comp hh
  exact contMDiff_equivTangentBundleProd_symm.comp (hg.prodMk hq)

/-- A smooth velocity depending on time and a finite-dimensional parameter has
an actual smooth local solution starting at the identity. The time interval and
parameter neighborhood are produced; no uniformity over input velocities is
asserted. The family itself is globally smooth, while its ODE holds on the tube. -/
theorem exists_smooth_local_group_ode (b : ℝ × P → E) (hb : ContDiff ℝ ∞ b) (x₀ : P) :
    ∃ (γ : ℝ × P → G) (U : Set P) (T : ℝ),
      ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ ∧ (∀ x, γ (0, x) = 1) ∧
      IsOpen U ∧ x₀ ∈ U ∧ 0 < T ∧
      ∀ x ∈ U, ∀ t ∈ Set.Ioo (-T) T,
        HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ (s, x)) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (mulInvariantVectorField (I := I) (b (t, x)) (γ (t, x)))) := by
  obtain ⟨Φ, W, T, hΦ, hzero, hW, hp, hT, hd⟩ :=
    exists_global_smooth_local_flow (clockField (I := I) (G := G) b)
      (contMDiff_clockField b hb) ((1 : G), (x₀, 0))
  let γ : ℝ × P → G := fun q => (Φ (q.1, ((1 : G), (q.2, 0)))).1
  let U : Set P := (fun x => ((1 : G), (x, (0 : ℝ)))) ⁻¹' W
  have hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ :=
    contMDiff_fst.comp (hΦ.comp
      (contDiff_fst.contMDiff.prodMk (contMDiff_const.prodMk
        (contDiff_snd.contMDiff.prodMk_space contMDiff_const))))
  have hU : IsOpen U := hW.preimage (continuous_const.prodMk
    (continuous_id.prodMk continuous_const))
  refine ⟨γ, U, T, hγ, fun x => by simp [γ, hzero], hU, hp, hT, ?_⟩
  intro x hx t ht
  have hd' (s : ℝ) (hs : s ∈ Set.Ioo (-T) T) := hd (1, (x, 0)) hx s hs
  have hq (s : ℝ) (hs : s ∈ Set.Ioo (-T) T) :
      HasDerivAt (fun r => (Φ (r, ((1 : G), (x, 0)))).2) (0, 1) s := by
    have h := ((hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, P × ℝ))
      (Φ (s, ((1 : G), (x, 0))))).comp s (hd' s hs)).hasFDerivAt.hasDerivAt
    convert! h using 1
    change ((0 : P), (1 : ℝ)) = (1 : ℝ) • (0, 1)
    exact (one_smul ℝ ((0 : P), (1 : ℝ))).symm
  have hl (s : ℝ) : HasDerivAt (fun r : ℝ => (x, r)) (0, 1) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  have heq : Set.EqOn (fun r => (Φ (r, ((1 : G), (x, 0)))).2)
      (fun r => (x, r)) (Set.Ioo (-T) T) := by
    apply (convex_Ioo (-T) T).eqOn_of_fderivWithin_eq
      (fun s hs => (hq s hs).differentiableAt.differentiableWithinAt)
      (fun s _ => (hl s).differentiableAt.differentiableWithinAt)
      isOpen_Ioo.uniqueDiffOn
    · intro s hs
      rw [(hq s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs),
        (hl s).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs)]
    · exact ⟨neg_neg_of_pos hT, hT⟩
    · simp [hzero]
  have hg := (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, P × ℝ))
    (Φ (t, ((1 : G), (x, 0))))).comp t (hd' t ht)
  apply hg.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change (show ℝ from r) • mulInvariantVectorField (I := I)
    (b ((Φ (t, (1, (x, 0)))).2.2, (Φ (t, (1, (x, 0)))).2.1))
      (Φ (t, (1, (x, 0)))).1 =
    (show ℝ from r) • mulInvariantVectorField (I := I) (b (t, x)) (Φ (t, (1, (x, 0)))).1
  exact congrArg (fun q : P × ℝ => (show ℝ from r) •
    mulInvariantVectorField (I := I) (b (q.2, q.1)) (Φ (t, (1, (x, 0)))).1) (heq ht)

end LieGroup
