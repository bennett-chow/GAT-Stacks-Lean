/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Uniform tolerance for the actual harmonic-wedge variation coefficient. -/
namespace Real
/-- The explicit variation coefficient becomes small for a positive error
chosen using only its fixed constants and the desired tolerance. -/
theorem exists_pos_harmonic_wedge_variation_coefficient_lt
    (k : ℕ) (L C D V : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      V * (D * (C * δ) + 2 * (k : ℝ) * δ * (1 + C * δ) +
        2 * L ^ (k - 2) * (k : ℝ) * δ) < θ := by
  let F : ℝ → ℝ := fun δ =>
    V * (D * (C * δ) + 2 * (k : ℝ) * δ * (1 + C * δ) +
      2 * L ^ (k - 2) * (k : ℝ) * δ)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hc0 : ContinuousAt F 0 := hc.continuousAt
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp hc0 θ hθ
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hb := h (x := δ) (by simpa [Real.dist_eq, abs_of_pos hδ] using hδr)
  have hz : F 0 = 0 := by simp [F]
  rw [hz, Real.dist_eq, sub_zero] at hb
  exact ⟨δ, hδ, min_le_right _ _, (le_abs_self _).trans_lt hb⟩
end Real
