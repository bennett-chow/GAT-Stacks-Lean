/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.AtTopBot.Basic

/-! A slow monotone diagonal for eventually valid row properties. The row
index tends to infinity while the original column sequence remains unchanged. -/

open Filter
namespace Filter

/-- A slow monotone diagonal preserves every eventually valid row property
while its row index tends to infinity. The column index is unchanged. -/
theorem exists_slow_diagonal_of_eventually {p : ℕ → ℕ → Prop}
    (hp : ∀ k, ∀ᶠ n in atTop, p k n) :
    ∃ k : ℕ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, p (k n) n := by
  classical
  choose N hN using fun k => eventually_atTop.mp (hp k)
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n
  refine ⟨k, ?_, ?_, ?_⟩
  · intro n m hnm
    exact Nat.findGreatest_mono (fun _ hj => hj.trans hnm) hnm
  · apply tendsto_atTop.mpr
    intro j
    refine eventually_atTop.mpr ⟨max j (N j), fun n hn => ?_⟩
    exact Nat.le_findGreatest ((le_max_left j (N j)).trans hn)
      ((le_max_right j (N j)).trans hn)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (k n) n (Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn)

end Filter
