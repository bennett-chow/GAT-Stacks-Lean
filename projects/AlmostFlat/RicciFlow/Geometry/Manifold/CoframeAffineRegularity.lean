/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeMapRegularity

/-! # Smooth affine realization of a C¹ coframe diffeomorphism

Both directions are upgraded, preserving exactly the underlying maps. The
inverse coframe transport equation is derived from the actual chain rule.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped ContDiff Manifold
namespace LocalCoframe
variable {P Q E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ P H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A C¹ diffeomorphism with constant invertible coframe transport is a
smooth diffeomorphism with exactly the same forward and inverse maps. -/
theorem exists_smooth_diffeomorph_of_coframe_pullback {ι : Type*}
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ x : M, TangentSpace I x →L[ℝ] E)
    (hinverse : ∀ i, ∀ z ∈ (c i).target, (theta z).IsInvertible)
    (hc : ∀ i, ∀ x ∈ (c i).source,
      (theta (c i x)).comp (mfderiv I 𝓘(ℝ, Q) (c i) x) = omega x)
    (Φ : Diffeomorph I I M M 1) (A : E ≃L[ℝ] E)
    (hΦ : ∀ x, (omega (Φ x)).comp (mfderiv I I Φ x) =
      A.toContinuousLinearMap.comp (omega x)) :
    ∃ Ψ : Diffeomorph I I M M ∞,
      (Ψ : M → M) = Φ ∧ (Ψ.symm : M → M) = Φ.symm := by
  have hsm := contMDiff_diffeomorph_of_coframe_pullback c hcover theta htheta
    omega hinverse hc Φ A.toContinuousLinearMap hΦ
  have hinv : ∀ x, (omega (Φ.symm x)).comp (mfderiv I I Φ.symm x) =
      A.symm.toContinuousLinearMap.comp (omega x) := by
    intro x
    have hid : (Φ ∘ Φ.symm : M → M) = id := funext Φ.apply_symm_apply
    have hcancel : (mfderiv I I Φ (Φ.symm x)).comp (mfderiv I I Φ.symm x) =
        ContinuousLinearMap.id ℝ P := by
      rw [← mfderiv_comp x (Φ.contMDiff.mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp)), hid, mfderiv_id]
      rfl
    ext v
    apply A.injective
    change A (omega (Φ.symm x) (mfderiv I I Φ.symm x v)) = A (A.symm (omega x v))
    rw [A.apply_symm_apply]
    have he := congrArg (fun T => T (mfderiv I I Φ.symm x v)) (hΦ (Φ.symm x))
    change omega (Φ (Φ.symm x))
      (mfderiv I I Φ (Φ.symm x) (mfderiv I I Φ.symm x v)) =
        A (omega (Φ.symm x) (mfderiv I I Φ.symm x v)) at he
    have hcancelv := congrArg (fun T : P →L[ℝ] P => T v) hcancel
    change mfderiv I I Φ (Φ.symm x) (mfderiv I I Φ.symm x v) = v at hcancelv
    rw [hcancelv] at he
    exact he.symm.trans (congrArg (fun y => omega y v) (Φ.apply_symm_apply x))
  have hsmi := contMDiff_diffeomorph_of_coframe_pullback c hcover theta htheta
    omega hinverse hc Φ.symm A.symm.toContinuousLinearMap hinv
  exact ⟨{ toEquiv := Φ.toEquiv, contMDiff_toFun := hsm, contMDiff_invFun := hsmi },
    rfl, rfl⟩

end LocalCoframe
