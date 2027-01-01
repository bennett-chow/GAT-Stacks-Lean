/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Passing to a limit through fixed approximants and a double approximation. -/
open Set Filter Metric
open scoped Topology

/-- Fixed-row convergence and a vanishing double approximation identify the
limit of the original sequence in a metric space. -/
theorem Filter.tendsto_of_double_approximation
    {Z : Type*} [PseudoMetricSpace Z] {u : ℕ → Z} {A : ℕ → ℕ → Z}
    {b : ℕ → Z} {z : Z} (hA : ∀ m, Tendsto (A m) atTop (𝓝 (b m)))
    (hb : Tendsto b atTop (𝓝 z))
    (herr : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ i in atTop, dist (u i) (A m i) < ε) :
    Tendsto u atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨m, hm, hmz⟩ := ((herr (ε / 3) hthird).and
    (Metric.tendsto_nhds.mp hb (ε / 3) hthird)).exists
  filter_upwards [hm, Metric.tendsto_nhds.mp (hA m) (ε / 3) hthird] with i hi him
  have htri := (dist_triangle (u i) (A m i) z).trans
    (add_le_add le_rfl (dist_triangle (A m i) (b m) z))
  linarith
