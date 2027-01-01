/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.WeakRealizationAt
import RicciFlow.Geometry.Manifold.OneFormCoordinates
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Actual manifold realization charts from a weak Maurer--Cartan coframe -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory Set Metric Manifold
open scoped Topology ContDiff Manifold
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ P H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
private local instance : CompleteSpace P := FiniteDimensional.complete ℝ P

/-- Chartwise weak MC data produce an actual normalized C1 realization chart
at every point where the original one-form is bijective. The chart's actual
differential pulls back the constructed arbitrary-Lie-algebra local coframe.
No integrating group or solvability assumption is used. -/
theorem exists_partialDiffeomorph_realization_of_weak_in_chart
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] L) (p : M)
    (homega : ContinuousOn (oneFormInExtChart omega p) (extChartAt I p).target)
    (hweak : HasWeakMaurerCartanEquationOn
      (oneFormInExtChart omega p) (extChartAt I p).target μ)
    (hcoframe : Function.Bijective (omega p)) :
    ∃ c : PartialDiffeomorph I 𝓘(ℝ, L) M L 1,
      p ∈ c.source ∧ c p = 0 ∧
      (∀ z ∈ c.target, (realizationForm z).IsInvertible) ∧
      ∀ x ∈ c.source,
        (realizationForm (c x)).comp (mfderiv I 𝓘(ℝ, L) c x) = omega x := by
  let e := extChartAt I p
  obtain ⟨r, hr, -, f, hf, hfp, hdf⟩ :=
    exists_C1_local_realization_of_weak_at (isOpen_extChartAt_target p)
      (mem_extChartAt_target p) homega hweak
  let U := e.source ∩ e ⁻¹' ball (e p) r
  have hU : IsOpen U := isOpen_extChartAt_preimage' p isOpen_ball
  have hp : p ∈ U := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
  have he : ContMDiffOn I 𝓘(ℝ, P) 1 e U :=
    contMDiffOn_extChartAt.mono
      (fun x hx => by simpa only [e, extChartAt_source] using hx.1)
  let F : M → L := f ∘ e
  have hF : ContMDiffOn I 𝓘(ℝ, L) 1 F U :=
    hf.contMDiffOn.comp he (fun _ hx => hx.2)
  have hFzero : F p = 0 := hfp
  have hFinv (x : M) (hx : x ∈ U) : (realizationForm (F x)).IsInvertible :=
    (hdf _ hx.2).1
  have hFpull (x : M) (hx : x ∈ U) :
      (realizationForm (F x)).comp (mfderiv I 𝓘(ℝ, L) F x) = omega x := by
    have hfd := (hf.contDiffAt (isOpen_ball.mem_nhds hx.2)).differentiableAt_one.hasFDerivAt
    have hed := (he.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp x hfd.hasMFDerivAt.mdifferentiableAt hed
    rw [hfd.hasMFDerivAt.mfderiv] at hcomp
    change mfderiv I 𝓘(ℝ, L) F x = (fderiv ℝ f (e x)).comp
      (mfderiv I 𝓘(ℝ, P) e x) at hcomp
    rw [hcomp, ← ContinuousLinearMap.comp_assoc]
    dsimp only [F, Function.comp_def]
    rw [(hdf _ hx.2).2]
    exact oneFormInExtChart_comp_mfderiv omega p hx.1
  obtain ⟨v, hv⟩ := hFinv p hp
  let w : P ≃L[ℝ] L :=
    (LinearEquiv.ofBijective (omega p).toLinearMap hcoframe).toContinuousLinearEquiv
  have hw (u : P) : w u = omega p u := rfl
  have hd : mfderiv I 𝓘(ℝ, L) F p = (w.trans v.symm).toContinuousLinearMap := by
    ext u
    apply v.injective
    have h := congrArg (fun T : P →L[ℝ] L => T u) (hFpull p hp)
    rw [← hv] at h
    change v (mfderiv I 𝓘(ℝ, L) F p u) = v (v.symm (w u))
    rw [v.apply_symm_apply, hw]
    exact h
  have hmd := (hF.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hderiv : fderiv ℝ (writtenInExtChartAt I 𝓘(ℝ, L) p F) (extChartAt I p p) =
      mfderiv I 𝓘(ℝ, L) F p := by
    rw [hmd.mfderiv_abuse, I.range_eq_univ, fderivWithin_univ]
  obtain ⟨c, hpc, hcU, hFc⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn
      (n := 1) le_rfl (by simp) hU hp hF
      (by rw [hderiv, hd]; exact ⟨w.trans v.symm, rfl⟩)
  refine ⟨c, hpc, (hFc hpc).symm.trans hFzero, ?_, ?_⟩
  · intro z hz
    have hx := c.toPartialEquiv.map_target hz
    have heq : F (c.symm z) = z := (hFc hx).trans (c.toPartialEquiv.right_inv hz)
    rw [← heq]
    exact hFinv _ (hcU hx)
  · intro x hx
    have hcF : (c : M → L) =ᶠ[𝓝 x] F := by
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact (hFc hy).symm
    have hdc : mfderiv I 𝓘(ℝ, L) c x = mfderiv I 𝓘(ℝ, L) F x := by
      exact (((hF.contMDiffAt (hU.mem_nhds (hcU hx))).mdifferentiableAt
        (by simp)).hasMFDerivAt.congr_of_eventuallyEq_abuse hcF).mfderiv
    rw [hdc, ← hFc hx]
    exact hFpull x (hcU hx)

end LieAlgebra
