/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Positive separation after shrinking finitely many disjoint closed balls. -/
noncomputable section
open Set Metric Filter
open scoped Topology NNReal

/-- Strictly shrinking finitely many disjoint closed balls gives a uniform
positive separation, without properness or a geodesic hypothesis. -/
theorem Metric.exists_uniform_separation_shrunk_closedBalls
    {X ι : Type*} [PseudoMetricSpace X] [Finite ι]
    (z : ι → X) (r R : ι → ℝ) (hrR : ∀ j, r j < R j)
    (hdis : Pairwise (fun j k => Disjoint (closedBall (z j) (R j))
      (closedBall (z k) (R k)))) :
    ∃ d : ℝ≥0, 0 < d ∧ ∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (r j),
      ∀ y ∈ closedBall (z k) (r k), (d : ℝ) ≤ dist x y := by
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, t < R j - r j := by
    exact eventually_all.mpr fun j =>
      (gt_mem_nhds (sub_pos.mpr (hrR j))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  refine ⟨⟨t, ht0.le⟩, ht0, ?_⟩
  intro j k hjk x hx y hy
  have houter : y ∈ closedBall (z k) (R k) := closedBall_subset_closedBall (hrR k).le hy
  have hynot : y ∉ closedBall (z j) (R j) := by
    intro hyj
    exact Set.disjoint_left.mp (hdis hjk) hyj houter
  have hyfar : R j < dist y (z j) := lt_of_not_ge hynot
  have hxnear : dist x (z j) ≤ r j := hx
  have htri := dist_triangle y x (z j)
  rw [dist_comm y x] at htri
  have hbound := ht j
  change t ≤ dist x y
  linarith
