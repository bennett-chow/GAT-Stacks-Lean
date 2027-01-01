/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.MetricSpace.DenseExtension
import Mathlib.Topology.MetricSpace.Completion

/-!
# Exact image and uniqueness of a compact completion marking

Extend the original Lipschitz map along the canonical completion inclusion.
Compactness identifies its image with the closure of the original image;
density gives uniqueness among all continuous extensions.
-/

open Set UniformSpace

/-- The actual completion has a unique continuous extension of a Lipschitz map,
with unchanged Lipschitz constant and exact closed image. -/
theorem LipschitzWith.exists_unique_completion_extension_of_compact
    {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    [CompactSpace (Completion X)] {K : NNReal} {f : X → Y}
    (hf : LipschitzWith K f) :
    ∃ F : Completion X → Y, LipschitzWith K F ∧
      (∀ x : X, F (x : Completion X) = f x) ∧
      range F = closure (range f) ∧
      ∀ G : Completion X → Y, Continuous G →
        (∀ x : X, G (x : Completion X) = f x) → G = F := by
  obtain ⟨F, hF, htrace⟩ := Completion.denseRange_coe.exists_lipschitz_extension f
    (K := K) (fun x y => by simpa only [Completion.edist_eq] using hf x y)
  have hsub : range f ⊆ range F := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x : Completion X), htrace x⟩
  have hclosed : IsClosed (range F) := isCompact_range hF.continuous |>.isClosed
  have himage : range F = closure (range f) := by
    apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact Completion.denseRange_coe.induction_on
        (p := fun z => F z ∈ closure (range f)) z
        (isClosed_closure.preimage hF.continuous)
        (fun x => by rw [htrace]; exact subset_closure (mem_range_self x))
    · exact closure_minimal hsub hclosed
  refine ⟨F, hF, htrace, himage, ?_⟩
  intro G hG hGtrace
  funext z
  exact Completion.denseRange_coe.induction_on z
    (isClosed_eq hG hF.continuous)
    (fun x => (hGtrace x).trans (htrace x).symm)
