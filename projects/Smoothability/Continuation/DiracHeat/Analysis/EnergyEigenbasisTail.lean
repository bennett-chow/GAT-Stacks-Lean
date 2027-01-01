import Continuation.DiracHeat.Analysis.WeakEnergyEigenspace
import Continuation.DiracEnergy.Analysis.EnergyEigenbasis

/-! Original remaining eigenrate and weak H1 lift declarations. -/

noncomputable section

open RCLike Module.End

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- No imaginary eigenvalues are introduced by working over `ℂ`. -/
theorem energyResolvent_eigenvalue_eq_ofReal_re (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {μ : 𝕜} (hμ : HasEigenvalue (energyResolvent i D h).toLinearMap μ) :
    (re μ : 𝕜) = μ :=
  conj_eq_iff_re.mp ((energyResolvent_isSymmetric i D h).conj_eigenvalue_eq_self hμ)

/-- Squared-operator rates are inverse resolvent eigenvalues minus its unit shift. -/
def energyEigenrate (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (j : EnergyEigenmode i D h) : ℝ := (re (j.1 : 𝕜))⁻¹ - 1

/-- Every rate of this actual basis is nonnegative. -/
theorem energyEigenrate_nonneg (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i) (j : EnergyEigenmode i D h) : 0 ≤ energyEigenrate i D h j := by
  have he := energyResolvent_eigenvalue_eq_ofReal_re i D h j.1.property
  have hμ : HasEigenvalue (energyResolvent i D h).toLinearMap (re (j.1 : 𝕜) : 𝕜) :=
    he.symm ▸ j.1.property
  exact energyResolvent_inv_eigenvalue_sub_one_nonneg i D h hd hμ

/-- Removing and restoring the shift recovers precisely the same eigenvalue. -/
theorem energyEigenrate_inv_add_one (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (j : EnergyEigenmode i D h) :
    ((energyEigenrate i D h j + 1 : ℝ) : 𝕜)⁻¹ = (j.1 : 𝕜) := by
  simp only [energyEigenrate, sub_add_cancel, RCLike.ofReal_inv, inv_inv]
  exact energyResolvent_eigenvalue_eq_ofReal_re i D h j.1.property

/-- The original form-domain lift of a basis vector, obtained from the proved
weak/resolvent equivalence rather than an assumed smooth eigenfunction. -/
def energyEigenvectorLift (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (j : EnergyEigenmode i D h) :
    weakEnergyEigenspace i D (energyEigenrate i D h j) :=
  (weakEnergyEigenspaceEquiv i D h (energyEigenrate i D h j)
    (ne_of_gt (add_pos_of_nonneg_of_pos (energyEigenrate_nonneg i D h hd j) zero_lt_one))).symm
    ⟨energyEigenbasis i D h hc hd j, by
      rw [mem_eigenspace_iff, energyEigenrate_inv_add_one]
      exact energyEigenbasis_apply i D h hc hd j⟩

/-- The form-domain lift has exactly the original Hilbert basis vector as its inclusion. -/
theorem energyEigenvectorLift_inclusion (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (j : EnergyEigenmode i D h) :
    i (energyEigenvectorLift i D h hc hd j) = energyEigenbasis i D h hc hd j := by
  let e := weakEnergyEigenspaceEquiv i D h (energyEigenrate i D h j)
    (ne_of_gt (add_pos_of_nonneg_of_pos (energyEigenrate_nonneg i D h hd j) zero_lt_one))
  exact congrArg Subtype.val (e.apply_symm_apply _)

end ContinuousLinearMap
