/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.Tactic

/-! A canonical thickened-indicator collar on a metric ball. -/
noncomputable section
open Set Metric
open scoped NNReal
namespace Metric
variable {X : Type*} [MetricSpace X]

/-- The canonical thickened indicator supplies a Lipschitz ball collar, with
one on the closed inner ball and zero outside the open outer ball. -/
theorem exists_lipschitz_ball_collar (p : X) {r s : ℝ} (hrs : r < s) :
    ∃ (χ : X → ℝ) (D : ℝ≥0), LipschitzWith D χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x ∈ closedBall p r, χ x = 1) ∧
      ∀ x, s ≤ dist x p → χ x = 0 := by
  let hδ : 0 < s - r := sub_pos.mpr hrs
  let χ := thickenedIndicator hδ (closedBall p r)
  refine ⟨fun x => (χ x : ℝ), (s - r).toNNReal⁻¹, ?_, ?_, ?_, ?_⟩
  · exact lipschitzWith_thickenedIndicator hδ (closedBall p r)
  · intro x
    exact ⟨(χ x).coe_nonneg, by exact_mod_cast thickenedIndicator_le_one hδ (closedBall p r) x⟩
  · intro x hx
    have hh := thickenedIndicator_one hδ (closedBall p r) hx
    change (χ x : ℝ) = _
    rw [show χ x = _ from hh]
    rfl
  · intro x hx
    have hout : x ∉ thickening (s - r) (closedBall p r) := by
      intro h
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp h
      have htri := dist_triangle x y p
      have hy' : dist y p ≤ r := hy
      linarith
    have hh := thickenedIndicator_zero hδ (closedBall p r) hout
    change (χ x : ℝ) = _
    rw [show χ x = _ from hh]
    rfl
end Metric
