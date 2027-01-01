/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ScalarFlatChart

/-! # Flat preservation from local scalar equations and lower form bounds -/

open Filter
open scoped InnerProductSpace

namespace Real

variable {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {h A ε c : ℝ} {w : X → H}

/-- Input for one smooth regular-locus problem. The upper bound on the
flat form and the pole estimate are measured against the same reference
form T. No preliminary bound on the dual or Ricci identity is required. -/
def HasScalarFlatNode (h A ε c : ℝ) (w : X → H) : Prop :=
  (∀ y, w y ≠ 0) ∧ Continuous (fun y => ‖w y‖ ^ 2) ∧
    ∃ (G T : X → H → ℝ) (ψ : X → ℝ) (n : ℕ) (K D : ℝ),
      0 ≤ K ∧ 0 ≤ D ∧ (∀ y e, ‖⟪w y, e⟫_ℂ‖ ^ 2 ≤ K * T y e) ∧
      (∀ y e, A * ‖⟪w y, e⟫_ℂ‖ ^ 2 - ε * T y e ≤ G y e) ∧
      (∀ y e, c * T y e ≤ ‖e‖ ^ 2) ∧ (∀ y, ψ y ≤ 0) ∧
      Continuous ψ ∧ Tendsto ψ (cocompact X) atBot ∧
      HasScalarFlatCharts n h D w ψ (fun y => G y (w y)) T

/-- Supply all preliminary and contact data used for the flat node,
including the directional Ricci identity. -/
theorem HasScalarFlatNode.node_data (data : HasScalarFlatNode h A ε c w) (hc : 0 < c) :
    HasFlatNodeData h A ε c w := by
  obtain ⟨hw, hs, G, T, ψ, n, K, D, hk, hd, bound, old, lower, neg, hp, pole, charts⟩ := data
  exact ⟨hw, hs, flat_dual_bddAbove hw hc hk bound lower, G, T, ψ, _, old, lower, neg, hp, pole,
    charts.normal_lines hw hc hd lower⟩

/-- At a smooth node the new form dominates the rank-one flat form
with coefficient A divided by 1 + ε/c. With ε zero this is exact. -/
theorem HasScalarFlatNode.dominates (data : HasScalarFlatNode h A ε c w)
    (hh : 0 < h) (ha : 0 < A) (he : 0 ≤ ε) (hc : 0 < c) (x : X) (e : H) :
    A / (1 + ε / c) * ‖⟪w x, e⟫_ℂ‖ ^ 2 ≤ ‖e‖ ^ 2 := by
  let _ : Nonempty X := ⟨x⟩
  have ht := (data.node_data hc).trace_comparison.trace_le hh ha he hc x
  exact (rank_one_dominates ha (div_nonneg he hc.le) (sq_nonneg _) (sq_nonneg _)
    (Complex.flat_component_le (w x) e) ht).1

end Real
