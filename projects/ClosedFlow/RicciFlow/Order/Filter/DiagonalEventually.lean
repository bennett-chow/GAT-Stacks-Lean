/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Data.Nat.Find
/-! # An eventual diagonal through countably many eventual properties -/
open Filter

/-- If each natural-indexed condition eventually holds along a sequence,
choose a row index tending to infinity so the corresponding diagonal condition
eventually holds. No monotonicity of the conditions is assumed. -/
theorem Filter.exists_diagonal_eventually {R : ℕ → ℕ → Prop}
    (hR : ∀ k, ∀ᶠ n in atTop, R k n) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ n in atTop, R (κ n) n := by
  classical
  choose N hN using fun k => eventually_atTop.mp (hR k)
  let κ (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  have hk (n : ℕ) (hn : N 0 ≤ n) : N (κ n) ≤ n :=
    Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn
  have hlim : Tendsto κ atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hn)
      (le_trans (le_max_right _ _) hn)
  refine ⟨κ, hlim, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  exact hN (κ n) n (hk n hn)
