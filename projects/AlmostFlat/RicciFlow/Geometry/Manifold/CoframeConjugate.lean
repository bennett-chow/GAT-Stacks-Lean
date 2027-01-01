/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeAffineRegularity

/-! # Transport of actual coframe symmetries across a C¹ atlas change

Conjugation by the actual C¹ comparison preserves the constant coefficient
map. Smooth realization charts then upgrade that same conjugate, in both
directions, without altering the underlying action.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace Diffeomorph
variable {P Q E H K M N : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace K] {J : ModelWithCorners ℝ Q K}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

/-- A genuine C¹ coframe comparison carries the original symmetry to its
literal conjugate, with exactly the same constant coefficient map. -/
theorem coframe_pullback_conjugate
    (e : Diffeomorph I J M N 1) (Φ : Diffeomorph I I M M 1)
    (omegaOld : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (omegaNew : ∀ x : N, TangentSpace J x →L[ℝ] E)
    (hrel : ∀ x, (omegaNew (e x)).comp (mfderiv I J e x) = omegaOld x)
    (A : E →L[ℝ] E)
    (hΦ : ∀ x, (omegaOld (Φ x)).comp (mfderiv I I Φ x) = A.comp (omegaOld x)) :
    let Ψ := (e.symm.trans Φ).trans e
    ∀ x, (omegaNew (Ψ x)).comp (mfderiv J J Ψ x) = A.comp (omegaNew x) := by
  intro Ψ x
  have hid : (e ∘ e.symm : N → N) = id := funext e.apply_symm_apply
  have hcancel : (mfderiv I J e (e.symm x)).comp (mfderiv J I e.symm x) =
      ContinuousLinearMap.id ℝ Q := by
    rw [← mfderiv_comp x (e.contMDiff.mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp)), hid, mfderiv_id]
    rfl
  have hreverse : (omegaOld (e.symm x)).comp (mfderiv J I e.symm x) = omegaNew x := by
    ext v
    have hh := congrArg (fun T => T (mfderiv J I e.symm x v)) (hrel (e.symm x))
    have hv := congrArg (fun T : Q →L[ℝ] Q => T v) hcancel
    change mfderiv I J e (e.symm x) (mfderiv J I e.symm x v) = v at hv
    change omegaNew (e (e.symm x))
      (mfderiv I J e (e.symm x) (mfderiv J I e.symm x v)) =
        omegaOld (e.symm x) (mfderiv J I e.symm x v) at hh
    rw [hv] at hh
    exact hh.symm.trans (congrArg (fun y => omegaNew y v) (e.apply_symm_apply x))
  have hchain : mfderiv J J Ψ x =
      ((mfderiv I J e (Φ (e.symm x))).comp (mfderiv I I Φ (e.symm x))).comp
        (mfderiv J I e.symm x) := by
    have h := mfderiv_comp x
      ((e.contMDiff.mdifferentiableAt (x := Φ (e.symm x)) (by simp)).comp (e.symm x)
        (Φ.contMDiff.mdifferentiableAt (by simp)))
      (e.symm.contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_comp (e.symm x) (e.contMDiff.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))] at h
    exact h
  change (omegaNew (e (Φ (e.symm x)))).comp (mfderiv J J Ψ x) = _
  rw [hchain, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    hrel, hΦ, ContinuousLinearMap.comp_assoc, hreverse]

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

/-- The original C¹ symmetry becomes a smooth symmetry after coframe
realization. Both maps are its literal conjugates and the constant coframe
transport equation is retained. -/
theorem exists_smooth_conjugate_of_coframe_pullback {ι : Type*}
    (e : Diffeomorph I J M N 1) (Φ : Diffeomorph I I M M 1)
    (omegaOld : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (omegaNew : ∀ x : N, TangentSpace J x →L[ℝ] E)
    (hrel : ∀ x, (omegaNew (e x)).comp (mfderiv I J e x) = omegaOld x)
    (A : E ≃L[ℝ] E)
    (hΦ : ∀ x, (omegaOld (Φ x)).comp (mfderiv I I Φ x) =
      A.toContinuousLinearMap.comp (omegaOld x))
    (c : ι → PartialDiffeomorph J 𝓘(ℝ, R) N R ∞)
    (hcover : ∀ x : N, ∃ i, x ∈ (c i).source)
    (theta : R → R →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (hinverse : ∀ i, ∀ z ∈ (c i).target, (theta z).IsInvertible)
    (hc : ∀ i, ∀ x ∈ (c i).source,
      (theta (c i x)).comp (mfderiv J 𝓘(ℝ, R) (c i) x) = omegaNew x) :
    ∃ Ψ : Diffeomorph J J N N ∞,
      (Ψ : N → N) = (fun x => e (Φ (e.symm x))) ∧
      (Ψ.symm : N → N) = (fun x => e (Φ.symm (e.symm x))) ∧
      ∀ x, (omegaNew (Ψ x)).comp (mfderiv J J Ψ x) =
        A.toContinuousLinearMap.comp (omegaNew x) := by
  let C := (e.symm.trans Φ).trans e
  have hC := e.coframe_pullback_conjugate Φ omegaOld omegaNew hrel
    A.toContinuousLinearMap hΦ
  obtain ⟨Ψ, hΨ, hΨinv⟩ := LocalCoframe.exists_smooth_diffeomorph_of_coframe_pullback
    c hcover theta htheta omegaNew hinverse hc C A hC
  refine ⟨Ψ, hΨ, hΨinv, ?_⟩
  intro x
  rw [hΨ]
  exact hC x

end Diffeomorph
