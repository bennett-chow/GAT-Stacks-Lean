import Continuation.DiracEnergy.Analysis.PeetreCoercivity

/-! Uniform norm control supplies positive quadratic coercivity, without choosing a new norm. -/

namespace IndexTheory.SpinCIndex.ProPeetreEnergyConsumer

/-- An existential uniform graph estimate supplies the shifted energy bound. -/
theorem shifted_energy_coercive_of_exists_peetre
    {𝕜 V H F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ B : NNReal, ∀ v, ‖v‖ ≤ (B : ℝ) * (‖D v‖ + ‖i v‖)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2 := by
  obtain ⟨B, hB⟩ := h
  exact shifted_energy_coercive_of_peetre i D B B.property hB

end IndexTheory.SpinCIndex.ProPeetreEnergyConsumer
