/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Basic.ENNReal.Operations
/-! # One near minimizer for all extended comparison costs -/
universe u
open scoped ENNReal
namespace ENNReal
/-- One actual near minimizer controls every comparison value, including infinite ones. -/
theorem exists_forall_le_add_of_pos {α : Sort u} [Nonempty α] (c : α → ℝ≥0∞)
    {ρ : ℝ≥0∞} (hρ : 0 < ρ) : ∃ a, ∀ b, c a ≤ c b + ρ := by
  by_cases h : (⨅ a, c a) = ∞
  · exact ⟨Classical.choice inferInstance,fun b => by
      have hb : c b = ∞ := top_unique (h ▸ iInf_le c b)
      simp [hb]⟩
  · obtain ⟨a,ha⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right h (ne_of_gt hρ))
    exact ⟨a,fun b => ha.le.trans (add_le_add (iInf_le c b) le_rfl)⟩
end ENNReal
