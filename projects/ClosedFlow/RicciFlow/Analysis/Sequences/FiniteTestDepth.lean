/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Nat.Find

/-! # Increasing finite test depth on all sufficiently late rows

Countably many eventual tests admit one depth tending to infinity, with all
tests below that depth holding on every sufficiently late ORIGINAL row. No
subsequence or change of the row index is necessary.
-/
set_option autoImplicit false
noncomputable section
open Filter
namespace RicciFlow.Analysis

/-- Diagonalize countably many eventual assertions without discarding rows. -/
theorem exists_finite_test_depth_tendsto_atTop
    (P : ℕ → ℕ → Prop) (hP : ∀ m, ∀ᶠ i in atTop, P m i) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ᶠ i in atTop, ∀ m ≤ d i, P m i := by
  classical
  have hf (j : ℕ) : ∀ᶠ i in atTop, ∀ m ≤ j, P m i := by
    have h := (eventually_all_finset (Finset.range (j + 1))).mpr (fun m _ => hP m)
    filter_upwards [h] with i hi m hm
    exact hi m (Finset.mem_range.mpr (by omega))
  choose N hN using (fun j => (eventually_atTop.mp (hf j)))
  let d (i : ℕ) := Nat.findGreatest (fun j => N j ≤ i) i
  refine ⟨d, ?_, ?_⟩
  · apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (max m (N m))] with i hi
    exact Nat.le_findGreatest ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)
  · filter_upwards [eventually_ge_atTop (N 0)] with i hi
    have hdi : N (d i) ≤ i := by
      exact Nat.findGreatest_spec (P := fun j => N j ≤ i) (m := 0) (Nat.zero_le i) hi
    exact hN (d i) i hdi

end RicciFlow.Analysis
