/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-! # A logarithmic pole from a defining function

The function on the compact space is positive exactly on the image
of the regular locus. Its positive superlevel sets are compact even
when the regular locus is not.
-/

open Filter Set Topology

namespace Real

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {ι : X → Y} {ρ : Y → ℝ}

/-- A continuous function whose positive locus is the chart image
gives a logarithm tending to minus infinity off compact subsets. -/
theorem tendsto_log_cocompact (hi : IsInducing ι) (hc : Continuous ρ)
    (reg : ∀ y, 0 < ρ y ↔ y ∈ range ι) :
    Tendsto (fun x => log (ρ (ι x))) (cocompact X) atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  let K := {y | exp b ≤ ρ y}
  have sub : K ⊆ range ι := fun y h => (reg y).mp ((exp_pos b).trans_le h)
  have hk : IsCompact K := (isClosed_le continuous_const hc).isCompact
  refine mem_cocompact.mpr ⟨ι ⁻¹' K, hi.isCompact_iff.mpr ?_, ?_⟩
  · rwa [image_preimage_eq_of_subset sub]
  intro x hx
  exact (log_le_iff_le_exp ((reg _).mpr (mem_range_self x))).mpr
    (le_of_not_ge (show ¬ exp b ≤ ρ (ι x) from hx))

end Real
