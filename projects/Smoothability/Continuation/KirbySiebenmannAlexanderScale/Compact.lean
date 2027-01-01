import Continuation.KirbySiebenmannAlexanderScale.Family
import Mathlib.Analysis.Normed.Group.Bounded

/-! A uniformly compact support of an original family supplies the needed bound on displacement. -/
noncomputable section
open Set
namespace Smoothability.TopologicalHomeomorphismFamily
variable {P F : Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup F]

/-- A compactly parametrized family supported on a single compact set has uniformly
bounded displacement over all original fibers, including the empty parameter space. -/
theorem exists_displacement_bound_of_compact_support (g : TopologicalHomeomorphismFamily P F)
    (K : Set F) (hK : IsCompact K) (hf : ∀ p x, x ∉ K → g.fiberHomeomorph p x = x) :
    ∃ C : ℝ, ∀ p x, ‖g.fiberHomeomorph p x - x‖ ≤ C := by
  let f (z : P × F) := g.fiberHomeomorph z.1 z.2 - z.2
  have hc : Continuous f := g.continuous_evaluation.sub continuous_snd
  obtain ⟨C, hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 C, fun p x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC (p, x) ⟨trivial, hx⟩).trans (le_max_right _ _)
  · rw [hf p x hx, sub_self, norm_zero]
    exact le_max_left _ _

end Smoothability.TopologicalHomeomorphismFamily
