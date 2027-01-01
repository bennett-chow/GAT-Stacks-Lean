/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.RightLimitClosure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! # Conull interval subsets supply every required right limit -/
open Set MeasureTheory
open scoped ENNReal NNReal Topology
namespace Set.OrdConnected
variable {I S : Set ℝ}
/-- A point of an interval with a strictly later interval point is a
right limit of any conull subset. Positive volume produces actual original times. -/
theorem mem_rightLimitClosure_of_conull (hI : OrdConnected I)
    (hnull : volume (I \ S) = 0) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    s ∈ rightLimitClosure S := by
  apply mem_rightLimitClosure_iff.mpr
  intro ε hε
  let v : ℝ := min t (s + ε / 2)
  have hsv : s < v := lt_min hst (by linarith)
  have hsub : Ioo s v ⊆ I := by
    intro x hx
    exact hI.out hs ht ⟨hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
  have hpos : 0 < volume (Ioo s v) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hsv)
  have hn : ¬ Ioo s v ⊆ I \ S := by
    intro h
    exact hpos.ne' (measure_mono_null h hnull)
  obtain ⟨x,hx,hnx⟩ := not_subset.mp hn
  have hxS : x ∈ S := by
    by_contra h
    exact hnx ⟨hsub hx,h⟩
  refine ⟨x,hxS,hx.1.le,?_⟩
  have hv : v ≤ s + ε / 2 := min_le_right _ _
  linarith [hx.2]
/-- Every point except the supremum of an interval bounded above is a
right limit of any conull subset, including the empty and singleton cases. -/
theorem sdiff_top_subset_rightLimitClosure_of_conull (hI : OrdConnected I)
    (hbounded : BddAbove I) (hnull : volume (I \ S) = 0) :
    I \ {sSup I} ⊆ rightLimitClosure S := by
  intro s hs
  have hlt : s < sSup I := lt_of_le_of_ne (le_csSup hbounded hs.1) hs.2
  obtain ⟨t,ht,hst⟩ := exists_lt_of_lt_csSup ⟨s,hs.1⟩ hlt
  exact hI.mem_rightLimitClosure_of_conull hnull hs.1 ht hst
/-- If the conull subset contains the supremum, its right-limit closure
contains the entire original interval. -/
theorem subset_rightLimitClosure_of_conull_of_top_mem (hI : OrdConnected I)
    (hbounded : BddAbove I) (hnull : volume (I \ S) = 0) (hT : sSup I ∈ S) :
    I ⊆ rightLimitClosure S := by
  intro s hs
  by_cases he : s = sSup I
  · exact subset_rightLimitClosure S (he ▸ hT)
  · exact hI.sdiff_top_subset_rightLimitClosure_of_conull hbounded hnull ⟨hs,he⟩
end Set.OrdConnected
