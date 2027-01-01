/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.OneSubInverse

/-!
# Finite resolvent power domains

Ranges of successive bounded-operator powers are nested. For an injective operator R,
the unbounded operator 1 - R inverse sends the range of its (k+1)-st power into
the range of its k-th power.
-/
noncomputable section
namespace ContinuousLinearMap
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem pow_range_succ_le (R : X →L[𝕜] X) (k : ℕ) :
    (R ^ (k + 1)).range ≤ (R ^ k).range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨R v, ?_⟩
  rw [pow_succ]
  rfl

theorem pow_range_succ_le_range (R : X →L[𝕜] X) (k : ℕ) :
    (R ^ (k + 1)).range ≤ R.range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨(R ^ k) v, ?_⟩
  rw [pow_succ']
  rfl

theorem oneSubInverse_mem_power_range
    (R : X →L[𝕜] X) (hR : Function.Injective R) (u : (R.oneSubInverse hR).domain)
    (k : ℕ) (hu : (u : X) ∈ (R ^ (k + 1)).range) :
    R.oneSubInverse hR u ∈ (R ^ k).range := by
  obtain ⟨w, hw⟩ := hu
  have heq : R ((R ^ k) w) = u := by
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact hw
  have hud : u = (⟨R ((R ^ k) w), ⟨(R ^ k) w, rfl⟩⟩ : (R.oneSubInverse hR).domain) :=
    Subtype.ext heq.symm
  have hAu : R.oneSubInverse hR u = (u : X) - (R ^ k) w := by
    rw [hud, oneSubInverse_apply]
  rw [hAu]
  exact (R ^ k).range.sub_mem (R.pow_range_succ_le k ⟨w, hw⟩) ⟨w, rfl⟩
end ContinuousLinearMap
