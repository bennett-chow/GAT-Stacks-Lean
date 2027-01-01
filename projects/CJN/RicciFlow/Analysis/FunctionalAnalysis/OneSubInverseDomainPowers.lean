/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.OneSubInverse

/-!
# The inverse generator preserves the smooth resolvent domain

For an injective bounded operator `R`, the operator `1 - R⁻¹` preserves
the intersection of the ranges of all powers of `R`.
-/
noncomputable section
namespace ContinuousLinearMap
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem oneSubInverse_mem_all_power_ranges
    (R : X →L[𝕜] X) (hR : Function.Injective R) (u : (R.oneSubInverse hR).domain)
    (hu : ∀ k : ℕ, (u : X) ∈ (R ^ k).range) :
    ∀ k : ℕ, R.oneSubInverse hR u ∈ (R ^ k).range := by
  intro k
  obtain ⟨w, hw⟩ := hu (k + 1)
  have heq : R ((R ^ k) w) = u := by
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact hw
  have hud : u = (⟨R ((R ^ k) w), ⟨(R ^ k) w, rfl⟩⟩ : (R.oneSubInverse hR).domain) :=
    Subtype.ext heq.symm
  have hAu : R.oneSubInverse hR u = (u : X) - (R ^ k) w := by
    rw [hud, oneSubInverse_apply]
  rw [hAu]
  exact (R ^ k).range.sub_mem (hu k) ⟨w, rfl⟩
end ContinuousLinearMap
