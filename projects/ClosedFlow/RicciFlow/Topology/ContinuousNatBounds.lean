/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.ContinuousBounds
import Mathlib.Algebra.Order.Floor.Ring

/-! # Continuous bounds for arbitrary numerical sequences -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace Real

/-- Every real sequence has a continuous positive bound for all natural indices
below the argument. No boundedness or regularity of the sequence is required. -/
theorem exists_continuous_pos_nat_bound (f : ℕ → ℝ) :
    ∃ C : C(ℝ, ℝ), ∀ x, 0 < C x ∧ ∀ n : ℕ, (n : ℝ) ≤ x → f n ≤ C x := by
  let F : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (Nat.ceil |x| + 1), |f i|
  have hlocal : ∀ x, ∃ A δ : ℝ, 0 < δ ∧
      ∀ᶠ y in 𝓝 x, F y ≤ A ∧ δ ≤ (1 : ℝ) := by
    intro x
    refine ⟨∑ i ∈ Finset.range (Nat.ceil (|x| + 1) + 1), |f i|, 1, zero_lt_one, ?_⟩
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const (lt_add_one |x|)] with y hy
    refine ⟨?_, le_rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right (Nat.ceil_mono hy.le) 1))
      (fun i _ _ => abs_nonneg (f i))
  obtain ⟨C, _, hC⟩ := TopologicalSpace.exists_continuous_pos_bounds_of_local_bounds hlocal
  refine ⟨C, fun x => ⟨(hC x).1, fun n hn => ?_⟩⟩
  have hnc : n ≤ Nat.ceil |x| := by
    exact_mod_cast hn.trans ((le_abs_self x).trans (Nat.le_ceil |x|))
  calc
    f n ≤ |f n| := le_abs_self _
    _ ≤ F x := Finset.single_le_sum (fun i _ => abs_nonneg (f i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hnc))
    _ ≤ C x := (hC x).2.2.1

end Real
