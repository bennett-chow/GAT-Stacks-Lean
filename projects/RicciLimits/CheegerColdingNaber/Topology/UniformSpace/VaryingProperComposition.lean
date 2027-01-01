/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-! Continuous compositions of uniformly close varying maps with bounded proper range. -/
open Set Filter
open scoped Topology
namespace Filter

/-- In a proper metric space, a bounded reference range makes continuous
composition preserve uniform closeness even when the source spaces vary. -/
theorem eventually_uniformly_close_comp_of_bounded_range
    {ι : Type*} {l : Filter ι} {X : ι → Type*}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {Z : Type*} [MetricSpace Z]
    (u v : ∀ i, X i → Y) (o : Y) {C : ℝ}
    (hv : ∀ i x, dist (v i x) o ≤ C)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, dist (u i x) (v i x) < ε)
    {ψ : Y → Z} (hψ : Continuous ψ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, dist (ψ (u i x)) (ψ (v i x)) < ε := by
  have huc : UniformContinuousOn ψ (Metric.closedBall o (|C| + 1)) :=
    (isCompact_closedBall o (|C| + 1)).uniformContinuousOn_of_continuous hψ.continuousOn
  intro ε hε
  obtain ⟨δ, hδ, hδclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hclose (min 1 δ) (lt_min zero_lt_one hδ)] with i hi
  intro x
  have hvC := (hv i x).trans (le_abs_self C)
  have hvB : v i x ∈ Metric.closedBall o (|C| + 1) := by
    change dist (v i x) o ≤ |C| + 1
    linarith
  have huB : u i x ∈ Metric.closedBall o (|C| + 1) := by
    have hh := dist_triangle (u i x) (v i x) o
    have hd := (hi x).trans_le (min_le_left 1 δ)
    change dist (u i x) o ≤ |C| + 1
    linarith
  exact hδclose (u i x) huB (v i x) hvB ((hi x).trans_le (min_le_right 1 δ))
end Filter
