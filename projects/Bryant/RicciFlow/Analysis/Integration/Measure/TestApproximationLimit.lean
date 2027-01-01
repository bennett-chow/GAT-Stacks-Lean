/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! # Ordered compact-test limits identify the same scalar limit -/
open Filter
open scoped Topology
namespace RicciFlow.Analysis.Integration.Measure

/-- First pass each fixed test along the approximant sequence, then send the test
index to infinity. Uniform eventual errors identify the full scalar limit without
interchanging these two limiting operations. -/
theorem eq_of_ordered_test_limits
    {u : ℕ → ℝ} {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto u atTop (𝓝 a))
    (hv : ∀ n, Tendsto (v n) atTop (𝓝 (w n)))
    (hw : Tendsto w atTop (𝓝 b))
    (he : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ᶠ j in atTop, |u j - v n j| ≤ ε) :
    a = b := by
  by_contra hn
  have hd : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hδ : 0 < |a - b| / 3 := by positivity
  obtain ⟨n₀, hn₀⟩ := he (|a - b| / 3) hδ
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hw) _ hδ)
  let n := max n₀ m
  have hleft : |a - w n| ≤ |a - b| / 3 :=
    le_of_tendsto (hu.sub (hv n)).abs (hn₀ n (le_max_left _ _))
  have hright : |w n - b| < |a - b| / 3 := by
    simpa only [Real.dist_eq] using hm n (le_max_right _ _)
  have htri : |a - b| ≤ |a - w n| + |w n - b| := by
    calc
      _ = |(a - w n) + (w n - b)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith

end RicciFlow.Analysis.Integration.Measure
