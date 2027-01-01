import Continuation.DiracEnergy.Analysis.EnergyResolvent
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral properties of the constructed energy resolvent

The compact spectral theorem is applied to the resolvent produced from the
original form-domain inclusion and differential. These results do not replace
geometric weak regularity, smooth eigenvector comparison or eigenvalue counting.
The inverse-resolvent parameter `μ⁻¹ - 1` is the squared-operator eigenvalue;
in particular its zero mode corresponds to the nonzero resolvent eigenvalue 1.
-/

noncomputable section

open RCLike InnerProductSpace Module.End
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every real eigenvalue of a dense-inclusion energy resolvent is positive. -/
theorem energyResolvent_eigenvalue_pos (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : DenseRange i) {μ : ℝ}
    (hμ : HasEigenvalue (energyResolvent i D h).toLinearMap (μ : 𝕜)) : 0 < μ := by
  have hn : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ
    (energyResolvent_isPositive i D h).re_inner_nonneg_right
  have hne : μ ≠ 0 := by
    intro hz
    obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
    have he := hf.apply_eq_smul
    have hzero : energyResolvent i D h f = 0 := by simpa [hz] using he
    exact hf.2 (energyResolvent_injective i D h hi (hzero.trans (map_zero _).symm))
  exact lt_of_le_of_ne hn hne.symm

/-- The shift by one bounds every real resolvent eigenvalue by one. -/
theorem energyResolvent_eigenvalue_le_one (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {μ : ℝ} (hμ : HasEigenvalue (energyResolvent i D h).toLinearMap (μ : 𝕜)) : μ ≤ 1 := by
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  have hb := energyResolvent_norm_le i D h f
  have he : energyResolvent i D h f = (μ : 𝕜) • f := hf.apply_eq_smul
  rw [he, norm_smul, norm_ofReal] at hb
  have hn := norm_pos_iff.mpr hf.2
  have habs : |μ| ≤ 1 := (mul_le_mul_iff_left₀ hn).mp (by simpa using hb)
  exact (le_abs_self μ).trans habs

/-- Removing the resolvent shift gives nonnegative squared-operator rates. -/
theorem energyResolvent_inv_eigenvalue_sub_one_nonneg
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : DenseRange i) {μ : ℝ}
    (hμ : HasEigenvalue (energyResolvent i D h).toLinearMap (μ : 𝕜)) :
    0 ≤ μ⁻¹ - 1 := by
  have hp := energyResolvent_eigenvalue_pos i D h hi hμ
  have hb := energyResolvent_eigenvalue_le_one i D h hμ
  apply sub_nonneg.mpr
  rw [← one_div μ]
  apply (le_div_iff₀ hp).mpr
  simpa using hb

/-- All nonzero resolvent eigenspaces are finite-dimensional over the original
scalar field. The squared-operator zero mode uses `μ = 1`, not `μ = 0`. -/
theorem energyResolvent_finiteDimensional_eigenspace
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : IsCompactOperator i) (μ : 𝕜) (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (eigenspace (energyResolvent i D h).toLinearMap μ) :=
  finite_dimensional_eigenspace (energyResolvent_isCompactOperator i D h hi) μ hμ

/-- Compactness and symmetry give spectral completeness of the constructed map. -/
theorem energyResolvent_eigenspaces_orthogonal_eq_bot
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : IsCompactOperator i) :
    (⨆ μ : 𝕜, eigenspace (energyResolvent i D h).toLinearMap μ)ᗮ = ⊥ :=
  orthogonalComplement_iSup_eigenspaces_eq_bot
    (energyResolvent_isCompactOperator i D h hi) (energyResolvent_isSymmetric i D h)

end ContinuousLinearMap
