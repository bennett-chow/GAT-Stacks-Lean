/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field

/-! Local approximation on compact sets and separation from the limit centers. -/

open Set Metric Filter
open scoped Topology

/-- One-sided approximation on compact interior sets excludes approximating
centers from a neighborhood of each point outside a relatively closed limit set. -/
theorem Metric.eventually_disjoint_ball_of_local_compact_approximation
    {X ι : Type*} [MetricSpace X] [ProperSpace X] {L : Filter ι}
    {U C : Set X} {Cs : ι → Set X} (hUC : IsOpen (U \ C))
    (happrox : ∀ K : Set X, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in L, ∀ y ∈ Cs i ∩ K, ∃ z ∈ C, dist y z < ε) :
    ∀ x ∈ U \ C, ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in L, Disjoint (ball x r) (Cs i) := by
  intro x hx
  obtain ⟨R, hR, hball⟩ := isOpen_iff.mp hUC x hx
  let r := R / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hKU : closedBall x r ⊆ U :=
    (closedBall_subset_ball hrR).trans (hball.trans sdiff_subset)
  refine ⟨r, hr, ?_⟩
  filter_upwards [happrox (closedBall x r) (isCompact_closedBall x r) hKU r hr] with i hi
  apply disjoint_left.mpr
  intro y hy hyC
  obtain ⟨z, hzC, hyz⟩ := hi y ⟨hyC, ball_subset_closedBall hy⟩
  have hzR : z ∈ ball x R := by
    have hyx : dist y x < r := hy
    have hz := dist_triangle z y x
    rw [dist_comm z y] at hz
    change dist z x < R
    dsimp [r] at hyx hyz
    linarith
  exact (hball hzR).2 hzC
