/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.SeparatedCocycle

/-! # Coherent coframe samples from a separated orthogonal orbit

One subgroup label is selected for each ordered pair of branch indices.
Correcting a sample by its label puts all samples near the reference coframe.
Changing the reference acts by the same subgroup element on every sample.
Indices are never identified when their coframe values happen to agree.
-/

noncomputable section
namespace LinearIsometryEquiv
variable {𝕜 E V β : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A separated orbit approximation constructs exact coherent labels and
corrected coframes. The last norm is in the actual reference coordinates;
thus the conclusion supplies both sample clustering and one common overlap
factor, while preserving every original branch index. -/
theorem exists_coherent_coframe_labels (q : β → V ≃ₗᵢ[𝕜] E)
    (J : Subgroup (E ≃ₗᵢ[𝕜] E)) {δ ε : ℝ}
    (hsep : ∀ a b : J, a ≠ b → δ ≤ ‖(a : E →L[𝕜] E) - (b : E →L[𝕜] E)‖)
    (hsmall : 3 * ε ≤ δ)
    (hnear : ∀ x y, ∃ a : J,
      ‖((q x).symm.trans (q y) : E →L[𝕜] E) - (a : E →L[𝕜] E)‖ < ε) :
    ∃ L : β → β → J,
      (∀ x y, ‖((q x).symm.trans (q y) : E →L[𝕜] E) - (L x y : E →L[𝕜] E)‖ < ε) ∧
      (∀ x y z, L y z * L x y = L x z) ∧ (∀ x, L x x = 1) ∧
      (∀ x z z', (q x).trans (L x z' : E ≃ₗᵢ[𝕜] E) =
        ((q x).trans (L x z : E ≃ₗᵢ[𝕜] E)).trans (L z z' : E ≃ₗᵢ[𝕜] E)) ∧
      ∀ x z, ‖((q z).symm.trans ((q x).trans (L x z : E ≃ₗᵢ[𝕜] E)) : E →L[𝕜] E) -
        ContinuousLinearMap.id 𝕜 E‖ < ε := by
  let T (x y : β) := (q x).symm.trans (q y)
  have htrans (x y z : β) : T y z * T x y = T x z := by
    ext v
    simp [T]
  obtain ⟨L, hL, hprod, hid⟩ := J.exists_near_isometryCocycle hsep hsmall T htrans hnear
  refine ⟨L, hL, hprod, hid, ?_, ?_⟩
  · intro x z z'
    ext v
    exact (congrArg (fun a : J => (a : E ≃ₗᵢ[𝕜] E) (q x v)) (hprod x z z')).symm
  · intro x z
    have heq :
        ((q z).symm.trans ((q x).trans (L x z : E ≃ₗᵢ[𝕜] E)) : E →L[𝕜] E) -
          ContinuousLinearMap.id 𝕜 E =
        ((L x z : E →L[𝕜] E) - (T x z : E →L[𝕜] E)).comp
          ((T x z).symm : E →L[𝕜] E) := by
      ext v
      simp [T]
    rw [heq, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, norm_sub_rev]
    exact hL x z

end LinearIsometryEquiv
