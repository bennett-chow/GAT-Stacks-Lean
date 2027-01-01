/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Find

/-! Slow diagonals retain every source index in eventual countable constructions. -/
open Filter

/-- A countable family of eventually valid conditions admits a parameter
increasing to infinity while its diagonal condition holds eventually. -/
theorem Filter.exists_slow_diagonal (P : ℕ → ℕ → Prop)
    (hP : ∀ n, ∀ᶠ i in atTop, P n i) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ i in atTop, P (k i) i := by
  classical
  let k (i : ℕ) := Nat.findGreatest (fun n => P n i) i
  refine ⟨k, ?_, ?_⟩
  · apply Filter.tendsto_atTop.mpr
    intro n
    filter_upwards [hP n, eventually_ge_atTop n] with i hi hni
    exact Nat.le_findGreatest hni hi
  · filter_upwards [hP 0] with i hi
    exact Nat.findGreatest_spec (P := fun n => P n i) (Nat.zero_le i) hi
