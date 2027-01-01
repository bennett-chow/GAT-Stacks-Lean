/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ConullRightLimitClosure
/-!
# Conull subsets of intervals and their right limits: the supremum

A conull subset `S` of an interval `I` bounded above has every point of `I` other than
`sSup I` in its right-limit closure
(`Set.OrdConnected.sdiff_top_subset_rightLimitClosure_of_conull`). Here the supremum is
required only when the interval actually contains it: the hypothesis is
`sSup I ∈ I → sSup I ∈ S`, which also covers intervals such as `[a, b)` with no retained
top. For `S ⊆ I` this condition is also necessary.

`Set.OrdConnected.subset_rightLimitClosure_of_conull_of_top_retained` was promoted from
main Codex's Section 7 WIP handoff (project notes),
originally unaccepted; independently re-elaborated and gated here. It generalizes the
production `Set.OrdConnected.subset_rightLimitClosure_of_conull_of_top_mem`, which assumes
`sSup I ∈ S` outright, and is proved from it and its `sdiff_top` companion.
-/
open Set MeasureTheory
namespace Set.OrdConnected
variable {I S : Set ℝ}

/-- Every point of an interval bounded above is a right limit of a conull subset
that retains the supremum whenever the interval contains it. -/
theorem subset_rightLimitClosure_of_conull_of_top_retained
    (hI : OrdConnected I) (hbounded : BddAbove I) (hnull : volume (I \ S) = 0)
    (hT : sSup I ∈ I → sSup I ∈ S) : I ⊆ rightLimitClosure S := by
  by_cases hmem : sSup I ∈ I
  · exact hI.subset_rightLimitClosure_of_conull_of_top_mem hbounded hnull (hT hmem)
  · intro s hs
    exact hI.sdiff_top_subset_rightLimitClosure_of_conull hbounded hnull
      ⟨hs, fun he => hmem (he ▸ hs)⟩

/-- For a conull subset of an interval bounded above, the whole interval lies in the
right-limit closure exactly when the supremum is retained whenever it is an interval point. -/
theorem subset_rightLimitClosure_iff_of_conull
    (hI : OrdConnected I) (hbounded : BddAbove I) (hnull : volume (I \ S) = 0)
    (hSI : S ⊆ I) : I ⊆ rightLimitClosure S ↔ (sSup I ∈ I → sSup I ∈ S) := by
  refine ⟨fun h hmem => ?_, hI.subset_rightLimitClosure_of_conull_of_top_retained hbounded hnull⟩
  obtain ⟨t, htS, hle, -⟩ := mem_rightLimitClosure_iff.mp (h hmem) 1 one_pos
  have heq : t = sSup I := le_antisymm (le_csSup hbounded (hSI htS)) hle
  exact heq ▸ htS
end Set.OrdConnected
