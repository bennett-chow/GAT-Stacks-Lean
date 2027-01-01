import Continuation.KirbySiebenmannE8Plumbing.All

/-! The branch sphere meets the third chain sphere and misses the fourth in the actual quotient. -/
noncomputable section
open Smoothability.EightPlumbing Smoothability.Kummer TauCeti

example : core 2 (center 7) = core 7 (center 2) :=
  (core_eq_iff (by decide : (2 : Fin 8) ≠ 7) _ _).mpr
    ⟨(e8Plumbing_adj _ _).mpr (by decide), rfl, rfl⟩

example (p q : ProjectiveLine) : core 3 p ≠ core 7 q := by
  intro h
  have he := ((core_eq_iff (by decide : (3 : Fin 8) ≠ 7) p q).mp h).1
  have hn : ¬e8Plumbing.toSimpleGraph.Adj 3 7 := by rw [e8Plumbing_adj]; decide
  exact hn he

example (z : OpenDisk × OpenDisk) :
    (crossing 2 7 z ∈ Set.range (core 2) ↔ (z.2 : ℂ) = 0) ∧
      (crossing 2 7 z ∈ Set.range (core 7) ↔ (z.1 : ℂ) = 0) :=
  crossing_core_axes ((e8Plumbing_adj 2 7).mpr (by decide)) z
