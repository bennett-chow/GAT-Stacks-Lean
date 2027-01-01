/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff

namespace HopfDistanceComparison

/-- A surjective map of compact nonempty metric spaces with distance error at
most ε bounds their Gromov–Hausdorff distance by ε/2. -/
theorem ghDist_le_half_distortion {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (p : X → Y) (hs : Function.Surjective p) (ε : ℝ)
    (h : ∀ u v, |dist u v - dist (p u) (p v)| ≤ ε) :
    GromovHausdorff.ghDist X Y ≤ ε / 2 := by
  let f : ↥(Set.univ : Set X) → Y := fun u ↦ p u
  have bound := GromovHausdorff.ghDist_le_of_approx_subsets f
    (ε₁ := 0) (ε₂ := ε) (ε₃ := 0) (fun x ↦ ⟨x, Set.mem_univ x, by simp⟩)
    (by
      intro y
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨⟨x, Set.mem_univ x⟩, by simp [f]⟩)
    (fun u v ↦ h u v)
  simpa using bound

#print axioms ghDist_le_half_distortion

end HopfDistanceComparison
