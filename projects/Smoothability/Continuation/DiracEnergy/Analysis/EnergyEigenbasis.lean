import Continuation.DiracEnergy.Analysis.EnergyResolvent
import Continuation.DiracEnergy.Analysis.CompactSelfAdjointEigenbasis


/-! The original energy eigenmode carrier and Hilbert eigenbasis. -/
noncomputable section

open RCLike Module.End

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Modes of the same resolvent, counting multiplicity over the original field. -/
abbrev EnergyEigenmode (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) :=
  Σ μ : Eigenvalues (energyResolvent i D h).toLinearMap,
    Fin (Module.finrank 𝕜 (eigenspace (energyResolvent i D h).toLinearMap μ))

/-- The actual compact energy resolvent supplies this complete Hilbert basis. -/
def energyEigenbasis (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) :
    HilbertBasis (EnergyEigenmode i D h) 𝕜 H :=
  IndexTheory.Analysis.injectiveCompactSelfAdjointEigenbasis (energyResolvent i D h)
    (energyResolvent_isCompactOperator i D h hc)
    (isSelfAdjoint_iff_isSymmetric.mpr (energyResolvent_isSymmetric i D h))
    (energyResolvent_injective i D h hd)

/-- Its spectral label is the eigenvalue of the original constructed resolvent. -/
theorem energyEigenbasis_apply (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (j : EnergyEigenmode i D h) :
    energyResolvent i D h (energyEigenbasis i D h hc hd j) =
      (j.1 : 𝕜) • energyEigenbasis i D h hc hd j :=
  IndexTheory.Analysis.injectiveCompactSelfAdjointEigenbasis_apply _ _ _ _ j

end ContinuousLinearMap
