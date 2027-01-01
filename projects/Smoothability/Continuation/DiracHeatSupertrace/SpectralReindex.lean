import Continuation.DiracHeat.Analysis.EnergyEigenbasisTail

/-! # Original energy-resolvent eigenvalues and their real squared rates -/

noncomputable section

open ContinuousLinearMap Module.End RCLike

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The original squared rate attached to an actual resolvent eigenvalue,
before choosing any multiplicity index. -/
def energyEigenvalueRate (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (μ : Eigenvalues (energyResolvent i D h).toLinearMap) : ℝ :=
  (re (μ : 𝕜))⁻¹ - 1

/-- The label is nonnegative by positivity of the same energy resolvent. -/
theorem energyEigenvalueRate_nonneg (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hd : DenseRange i) (μ : Eigenvalues (energyResolvent i D h).toLinearMap) :
    0 ≤ energyEigenvalueRate i D h μ := by
  have he := energyResolvent_eigenvalue_eq_ofReal_re i D h μ.property
  have hμ : HasEigenvalue (energyResolvent i D h).toLinearMap (re (μ : 𝕜) : 𝕜) :=
    he.symm ▸ μ.property
  exact energyResolvent_inv_eigenvalue_sub_one_nonneg i D h hd hμ

/-- Restoring the unit resolvent shift gives the same original eigenvalue. -/
theorem energyEigenvalueRate_inv_add_one (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (μ : Eigenvalues (energyResolvent i D h).toLinearMap) :
    ((energyEigenvalueRate i D h μ + 1 : ℝ) : 𝕜)⁻¹ = (μ : 𝕜) := by
  simp only [energyEigenvalueRate, sub_add_cancel, ofReal_inv, inv_inv]
  exact energyResolvent_eigenvalue_eq_ofReal_re i D h μ.property

end ContinuousLinearMap
