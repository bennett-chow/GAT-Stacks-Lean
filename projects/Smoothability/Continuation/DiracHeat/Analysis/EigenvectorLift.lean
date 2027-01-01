import Continuation.DiracHeat.Analysis.EnergyEigenbasisTail

/-! The original weak/resolvent inverse evaluated at an explicit eigenvector. -/
noncomputable section
open RCLike Module.End
namespace ContinuousLinearMap
variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The genuine weak H1 lift obtained from the original eigenspace equivalence. -/
def weakEnergyLift (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0) (f : H)
    (hf : energyResolvent i D h f = ((r + 1 : ℝ) : 𝕜)⁻¹ • f) :
    weakEnergyEigenspace i D r :=
  (weakEnergyEigenspaceEquiv i D h r hr).symm ⟨f, mem_eigenspace_iff.mpr hf⟩

/-- The inclusion is exactly the supplied original eigenvector. -/
theorem weakEnergyLift_inclusion (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0) (f : H)
    (hf : energyResolvent i D h f = ((r + 1 : ℝ) : 𝕜)⁻¹ • f) :
    i (weakEnergyLift i D h r hr f hf) = f :=
  congrArg Subtype.val ((weakEnergyEigenspaceEquiv i D h r hr).apply_symm_apply _)

/-- Its original formula is the shifted rate times the original energy solution. -/
theorem weakEnergyLift_val (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (r : ℝ) (hr : r + 1 ≠ 0) (f : H)
    (hf : energyResolvent i D h f = ((r + 1 : ℝ) : 𝕜)⁻¹ • f) :
    (weakEnergyLift i D h r hr f hf : V) = ((r + 1 : ℝ) : 𝕜) • energySolution i D h f := rfl

/-- On the original constructed basis this is literally the original donor H1 lift. -/
theorem weakEnergyLift_energyEigenbasis (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (j : EnergyEigenmode i D h)
    (hr : energyEigenrate i D h j + 1 ≠ 0)
    (hf : energyResolvent i D h (energyEigenbasis i D h hc hd j) =
      ((energyEigenrate i D h j + 1 : ℝ) : 𝕜)⁻¹ • energyEigenbasis i D h hc hd j) :
    weakEnergyLift i D h (energyEigenrate i D h j) hr (energyEigenbasis i D h hc hd j) hf =
      energyEigenvectorLift i D h hc hd j := rfl
end ContinuousLinearMap
