/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-! Approximate isometries extracted from the actual compact Gromov–Hausdorff distance. -/

noncomputable section

open Set Metric GromovHausdorff
open scoped ENNReal

namespace GromovHausdorff

/-- The optimal common embedding gives a map with small distortion and
dense image between the original spaces. No choice of basepoints is used. -/
theorem exists_approximation_of_ghDist_lt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y] {d : ℝ}
    (h : ghDist X Y < d) : ∃ f : X → Y,
      (∀ x z, |dist (f x) (f z) - dist x z| ≤ 2 * d) ∧
      ∀ y, ∃ x, dist (f x) y ≤ 2 * d := by
  obtain ⟨a, b, ha, hb, he⟩ := ghDist_eq_hausdorffDist X Y
  have hdist := he ▸ h
  have hfin : hausdorffEDist (range a) (range b) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty _) (range_nonempty _)
      (isCompact_range ha.continuous).isBounded (isCompact_range hb.continuous).isBounded
  have hf (x : X) : ∃ y, dist (a x) (b y) < d := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) hdist hfin
    exact ⟨y, hy⟩
  choose f hf using hf
  refine ⟨f, ?_, ?_⟩
  · intro x z
    rw [← hb.dist_eq, ← ha.dist_eq]
    have hh := dist_dist_dist_le (b (f x)) (b (f z)) (a x) (a z)
    rw [Real.dist_eq, dist_comm (b (f x)) (a x), dist_comm (b (f z)) (a z)] at hh
    linarith [hf x, hf z]
  · intro y
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) hdist hfin
    refine ⟨x, ?_⟩
    rw [← hb.dist_eq]
    have hh := dist_triangle (b (f x)) (a x) (b y)
    rw [dist_comm (b (f x)) (a x)] at hh
    linarith [hf x]

end GromovHausdorff
