/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.FiniteBracketing
import Mathlib.Basic.NNReal.Defs
/-! # Normalized bounds for compact real time sets -/
open Set Filter TopologicalSpace
open scoped Topology NNReal
/-- A compact real time set has a finite normalized past depth at any positive scale. -/
theorem IsCompact.exists_normalized_past_depth {I : Set ℝ} {K : Set I}
    (hK : IsCompact K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ L : NNReal, ∀ t ∈ K, T - (L : ℝ) * r ^ 2 ≤ (t : ℝ) := by
  obtain ⟨a,ha⟩ := (hK.image continuous_subtype_val).bddBelow
  let L := Real.toNNReal (max (T - a) 0 / r ^ 2)
  have hL : (L : ℝ) * r ^ 2 = max (T - a) 0 := by
    rw [Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) (sq_nonneg r))]
    exact div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hr))
  refine ⟨L,?_⟩
  intro t ht
  have hlow := ha (mem_image_of_mem (Subtype.val : I → ℝ) ht)
  have hmax := le_max_left (T - a) 0
  rw [hL]
  linarith

/-- A compact set strictly below a fixed top has a positive normalized top gap,
including when the compact set is empty. -/
theorem IsCompact.exists_normalized_top_gap {I : Set ℝ} {K : Set I}
    (hK : IsCompact K) {T r : ℝ} (hr : 0 < r)
    (htop : ∀ t ∈ K, (t : ℝ) < T) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ t ∈ K, (t : ℝ) ≤ T - gap * r ^ 2 := by
  by_cases hn : K.Nonempty
  · obtain ⟨q,hq,hmax⟩ := hK.exists_isMaxOn hn continuous_subtype_val.continuousOn
    let gap := (T - q) / r ^ 2
    have hg : 0 < gap := div_pos (sub_pos.mpr (htop q hq)) (sq_pos_of_pos hr)
    refine ⟨gap,hg,?_⟩
    intro t ht
    have he : gap * r ^ 2 = T - q := div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hr))
    rw [he,sub_sub_cancel]
    exact hmax ht
  · exact ⟨1,one_pos,fun t ht => False.elim (hn ⟨t,ht⟩)⟩
