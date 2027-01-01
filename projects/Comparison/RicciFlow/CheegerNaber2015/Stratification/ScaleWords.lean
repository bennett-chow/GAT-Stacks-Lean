/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecificLimits.Normed

/-! Polynomial counting of exceptional-scale patterns and geometric bounds for their costs. -/

noncomputable section

open Finset Filter
open scoped Topology

namespace Metric

/-- Positions of at most K exceptional scales among the first J refinement steps. -/
def exceptionalScalePatterns (J K : ℕ) : Finset (Finset ℕ) :=
  (range (K + 1)).biUnion (fun s => (range J).powersetCard s)

theorem mem_exceptionalScalePatterns {S : Finset ℕ} {J K : ℕ} :
    S ∈ exceptionalScalePatterns J K ↔ S ⊆ range J ∧ S.card ≤ K := by
  simp only [exceptionalScalePatterns, mem_biUnion, mem_range, mem_powersetCard]
  constructor
  · rintro ⟨s, hs, hS, rfl⟩
    exact ⟨hS, by omega⟩
  · rintro ⟨hS, hs⟩
    exact ⟨S.card, by omega, hS, rfl⟩

/-- The polynomial bound also applies when J is smaller than the exceptional-scale allowance. -/
theorem card_exceptionalScalePatterns_le (J K : ℕ) :
    (exceptionalScalePatterns J K).card ≤ (K + 1) * (J + 1) ^ K := by
  calc
    _ ≤ ∑ s ∈ range (K + 1), ((range J).powersetCard s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ range (K + 1), (J + 1) ^ K := by
      apply sum_le_sum
      intro s hs
      rw [card_powersetCard, card_range]
      exact (Nat.choose_le_pow J s).trans ((Nat.pow_le_pow_left (by omega : J ≤ J + 1) s).trans
        (Nat.pow_le_pow_right (by omega) (by simpa only [mem_range, Nat.lt_succ_iff] using hs)))
    _ = _ := by simp

/-- K expensive refinements cost a bounded factor times the J-fold ordinary cost. -/
theorem prod_scale_cost_le {S : Finset ℕ} {J K : ℕ} (hS : S.card ≤ K)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∏ i ∈ range J, (if i ∈ S then B else A) ≤ B ^ K * A ^ J := by
  rw [Finset.prod_ite]
  simp only [prod_const]
  apply mul_le_mul
  · apply pow_le_pow_right₀ hB
    have hsub : (range J).filter (· ∈ S) ⊆ S := fun _ hi => (mem_filter.mp hi).2
    exact (card_le_card hsub).trans hS
  · apply pow_le_pow_right₀ hA
    exact (card_filter_le ..).trans_eq (card_range _)
  · positivity
  · positivity

/-- A fixed-degree polynomial prefactor can be absorbed into an arbitrarily small
exponential loss uniformly at every nonnegative index. -/
theorem exists_polynomial_scale_bound (K : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ((J : ℝ) + 1) ^ K ≤ C * b ^ J := by
  have H := tendsto_pow_const_div_const_pow_of_one_lt K hb
  have he := (H.comp (tendsto_add_atTop_nat 1)).eventually_lt_const zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let C := max b (((N : ℝ) + 1) ^ K)
  have hb₀ := zero_lt_one.trans hb
  refine ⟨C, hb₀.trans_le (le_max_left _ _), fun J => ?_⟩
  by_cases hj : N ≤ J
  · have h := hN J hj
    change ((J + 1 : ℕ) : ℝ) ^ K / b ^ (J + 1) < 1 at h
    rw [div_lt_one (pow_pos hb₀ _), pow_succ, mul_comm (b ^ J) b, Nat.cast_add, Nat.cast_one] at h
    exact h.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hb₀.le _))
  · have h : ((J : ℝ) + 1) ^ K ≤ ((N : ℝ) + 1) ^ K :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : J + 1 ≤ N + 1)) _
    exact (h.trans (le_max_right _ _)).trans (le_mul_of_one_le_right (hb₀.trans_le
      (le_max_left _ _)).le (one_le_pow₀ hb.le))

end Metric
