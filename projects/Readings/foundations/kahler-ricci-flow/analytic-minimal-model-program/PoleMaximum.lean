/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Positive maxima on a regular locus and comparison on a finite grid -/

open Set

variable {X : Type*} [TopologicalSpace X]

/-- If a bounded summand is perturbed by a negative exhaustion, a
positive violation is attained on a fixed compact set. -/
theorem exists_isMaxOn_of_pole {f ℓ : X → ℝ} {M d : ℝ}
    (compact : ∀ r, IsCompact {x | r ≤ ℓ x}) (hd : 0 < d)
    (cf : Continuous f) (upper : ∀ x, f x ≤ M + d * ℓ x)
    {y : X} (pos : 0 < f y) :
    ∃ x ∈ {x | -M / d ≤ ℓ x}, IsMaxOn f univ x ∧ f y ≤ f x := by
  let K := {x | -M / d ≤ ℓ x}
  have inside : ∀ z, 0 < f z → z ∈ K := by
    intro z hz
    exact (div_le_iff₀ hd).mpr (by linarith [upper z, mul_comm d (ℓ z)])
  obtain ⟨x, hx, greatest⟩ := (compact _).exists_isMaxOn ⟨y, inside y pos⟩ cf.continuousOn
  have hy := greatest (inside y pos)
  refine ⟨x, hx, ?_, hy⟩
  intro z _
  by_cases p : 0 < f z
  · exact greatest (inside z p)
  exact (not_lt.mp p).trans (pos.le.trans hy)

/-- A bound on the increase at a spatial maximum of each new slice
propagates through any strictly increasing grid. -/
theorem le_of_pole_increments {ℓ : X → ℝ} {M d A L : ℝ} {v : ℕ → X → ℝ}
    {τ : ℕ → ℝ} {N : ℕ} (compact : ∀ r, IsCompact {x | r ≤ ℓ x}) (hd : 0 < d)
    (start : ∀ x, v 0 x ≤ A) (ha : 0 ≤ A) (hl : 0 ≤ L)
    (inc : ∀ j < N, τ j < τ (j + 1))
    (cont : ∀ j ≤ N, Continuous (v j))
    (upper : ∀ j ≤ N, ∀ x, v j x ≤ M + d * ℓ x)
    (step : ∀ j < N, ∀ x ∈ {x | -M / d ≤ ℓ x}, IsMaxOn (v (j + 1)) univ x →
      v (j + 1) x - v j x ≤ L * (τ (j + 1) - τ j)) :
    ∀ j ≤ N, ∀ x, v j x ≤ A + L * (τ j - τ 0) := by
  intro j hj
  induction j with
  | zero => simpa using start
  | succ j ih =>
    have prev := ih (Nat.le_of_succ_le hj)
    have mono : τ 0 ≤ τ (j + 1) := by
      have h : ∀ k ≤ N, τ 0 ≤ τ k := by
        intro k hk
        induction k with
        | zero => exact le_rfl
        | succ k h => exact (h (Nat.le_of_succ_le hk)).trans (inc k hk).le
      exact h _ hj
    intro y
    by_cases pos : 0 < v (j + 1) y
    · obtain ⟨x, hx, high, hxy⟩ :=
        exists_isMaxOn_of_pole compact hd (cont _ hj) (upper _ hj) pos
      linarith [step j hj x hx high, prev x]
    exact (not_lt.mp pos).trans (add_nonneg ha (mul_nonneg hl (sub_nonneg.mpr mono)))
