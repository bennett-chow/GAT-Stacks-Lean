/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.RightLimitClosure
/-! # Removing the supremum of a real interval -/
open Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace Set.OrdConnected
variable {I : Set ℝ}
/-- Removing the supremum of an interval bounded above leaves an interval. -/
theorem sdiff_top (hI : OrdConnected I) (hbounded : BddAbove I) :
    OrdConnected (I \ {sSup I}) := by
  constructor
  intro a ha b hb x hx
  refine ⟨hI.out ha.1 hb.1 hx,?_⟩
  have hbT : b < sSup I := lt_of_le_of_ne (le_csSup hbounded hb.1) hb.2
  exact ne_of_lt (hx.2.trans_lt hbT)
/-- If removing the supremum leaves a nonempty real interval, its supremum
is unchanged. The nonempty hypothesis is necessary for singleton domains. -/
theorem csSup_sdiff_top (hI : OrdConnected I) (hbounded : BddAbove I)
    (hn : (I \ {sSup I}).Nonempty) : sSup (I \ {sSup I}) = sSup I := by
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt hn
  · intro a ha
    exact le_csSup hbounded ha.1
  · intro w hw
    obtain ⟨a,ha⟩ := hn
    have haT : a < sSup I := lt_of_le_of_ne (le_csSup hbounded ha.1) ha.2
    obtain ⟨v,hvI,hvlow,hvT⟩ := (isLUB_csSup ⟨a,ha.1⟩ hbounded).exists_between
      (max_lt hw haT)
    have ham : max w a < (max w a + v) / 2 := by linarith
    have hmv : (max w a + v) / 2 < v := by linarith
    refine ⟨(max w a+v)/2,⟨hI.out ha.1 hvI
      ⟨(le_max_right _ _).trans ham.le,hmv.le⟩,ne_of_lt (hmv.trans_le hvT)⟩,
      (le_max_left _ _).trans_lt ham⟩
end Set.OrdConnected
