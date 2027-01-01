import Continuation.DiracEnergy.All

/-! A nonzero one-dimensional consumer of the unchanged energy construction. -/
noncomputable section
namespace Smoothability.DiracEnergyConsumer

private theorem identity_coercive :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℂ, c * ‖v‖ ^ 2 ≤
      ‖ContinuousLinearMap.id ℂ ℂ v‖ ^ 2 + ‖(0 : ℂ →L[ℂ] ℂ) v‖ ^ 2 := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro v
  simp

/-- The original constructor fixes a concrete nonzero vector for i = id and D = 0. -/
theorem identity_energyResolvent_one :
    ContinuousLinearMap.energyResolvent (ContinuousLinearMap.id ℂ ℂ)
      (0 : ℂ →L[ℂ] ℂ) identity_coercive 1 = 1 := by
  have hs := ContinuousLinearMap.energySolution_unique (ContinuousLinearMap.id ℂ ℂ)
    (0 : ℂ →L[ℂ] ℂ) identity_coercive 1 1 (by intro v; simp)
  change ContinuousLinearMap.energySolution (ContinuousLinearMap.id ℂ ℂ)
    (0 : ℂ →L[ℂ] ℂ) identity_coercive 1 = 1
  exact hs

/-- This consumer excludes a zero-map interpretation of the analytic constructor. -/
theorem identity_energyResolvent_ne_zero :
    ContinuousLinearMap.energyResolvent (ContinuousLinearMap.id ℂ ℂ)
      (0 : ℂ →L[ℂ] ℂ) identity_coercive ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h
  exact one_ne_zero (by simpa only [identity_energyResolvent_one, zero_apply] using h1)
end Smoothability.DiracEnergyConsumer
