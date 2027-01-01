/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff bounds from a surjective map

The actual map and a uniform distortion bound supply the sharp half-distortion
bound. The map need not be continuous or injective, and zero distortion is allowed.
-/

open Set Metric

namespace GromovHausdorff

/-- A surjective map of nonempty compact metric spaces with additive distortion at most
`ε` bounds their Gromov–Hausdorff distance by `ε / 2`. -/
theorem ghDist_le_of_surjective_distortion
    {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → Y} {ε : ℝ} (hf : Function.Surjective f)
    (h : ∀ x x' : X, |dist x x' - dist (f x) (f x')| ≤ ε) :
    ghDist X Y ≤ ε / 2 := by
  have hbound := ghDist_le_of_approx_subsets (s := (Set.univ : Set X))
    (fun x => f x.1) (ε₁ := 0) (ε₂ := ε) (ε₃ := 0)
    (fun x => ⟨x, Set.mem_univ x, by simp⟩)
    (fun y => by
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨⟨x, Set.mem_univ x⟩, by simp⟩)
    (fun x x' => h x.1 x'.1)
  simpa only [zero_add, add_zero] using hbound

end GromovHausdorff
