/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Choose
/-! # One subsequence for countably many vanishing pair costs -/
open Set Filter
open scoped ENNReal Topology
namespace Filter
/-- For countably many costs vanishing as both indices tend to infinity, one
strictly increasing subsequence controls its first n costs on the nth adjacent
pair at any prescribed positive tolerance. Infinite early costs are allowed. -/
theorem exists_strictMono_diagonal_pair_bound
    (c : ℕ → ℕ × ℕ → ℝ≥0∞)
    (hc : ∀ k, Tendsto (c k) atTop (𝓝 0))
    (ε : ℕ → ℝ≥0∞) (hε : ∀ n, 0 < ε n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n k, k ≤ n → c k (φ n, φ (n + 1)) < ε n := by
  have he : ∀ n, ∀ᶠ p : ℕ × ℕ in atTop, ∀ k ≤ n, c k p < ε n := by
    intro n
    exact (eventually_all_finite (finite_Iic n)).mpr fun k _ =>
      (hc k).eventually (gt_mem_nhds (hε n))
  have hex : ∀ n, ∃ N : ℕ × ℕ, ∀ p ≥ N, ∀ k ≤ n, c k p < ε n :=
    fun n => eventually_atTop.mp (he n)
  choose N hN using hex
  let B (n : ℕ) := max (N n).1 (N n).2
  let φ : ℕ → ℕ := fun n => Nat.recOn n (B 0) (fun k a => max (a + 1) (B (k + 1)))
  have hφB : ∀ n, B n ≤ φ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  refine ⟨φ, hφ, fun n k hk => hN n _ ?_ k hk⟩
  exact ⟨(le_max_left _ _).trans (hφB n),
    (le_max_right _ _).trans ((hφB n).trans (hφ.monotone (Nat.le_succ n)))⟩
end Filter
