/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! All-index vanishing majorants for bounded functions on varying domains. -/
noncomputable section
open Set Filter
open scoped Topology

/-- Uniform decay on varying nonempty domains admits an actual nonnegative
all-index majorant tending to zero. Only individual boundedness is required;
there is no assumed common bound or convergence rate. -/
theorem exists_nonneg_tendsto_zero_majorant
    (X : ℕ → Type*) [∀ i, Nonempty (X i)] (f : ∀ i, X i → ℝ)
    (hb : ∀ i, BddAbove (range (f i)))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, f i x < ε) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ i x, f i x ≤ δ i := by
  let δ (i : ℕ) := max 0 (sSup (range (f i)))
  have hδ (i : ℕ) : 0 ≤ δ i := le_max_left _ _
  refine ⟨δ, hδ, ?_, ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hf (ε / 2) (by positivity)] with i hi
    have hs : sSup (range (f i)) ≤ ε / 2 :=
      csSup_le (range_nonempty _) (by rintro y ⟨x, rfl⟩; exact (hi x).le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ i)]
    exact (max_le (by positivity) hs).trans_lt (half_lt_self hε)
  · intro i x
    exact (le_csSup (hb i) (mem_range_self x)).trans (le_max_right _ _)
