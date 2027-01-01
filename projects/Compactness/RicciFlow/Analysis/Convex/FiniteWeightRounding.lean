/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rational approximation of a finite probability vector

Round down the scaled weights and distribute the remaining integer units
over a subset of indices. The total mass remains exactly one and each weight
changes by at most the reciprocal denominator.
-/

/-- A finite probability vector can be rounded to denominator `N`, preserving
normalization and changing each coordinate by at most `1 / N`. -/
theorem Real.exists_nat_weights_approx {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1)
    {N : ℕ} (hN : 0 < N) :
    ∃ m : ι → ℕ, (∑ i, m i) = N ∧ ∀ i, |a i - (m i : ℝ) / N| ≤ 1 / N := by
  classical
  let k (i : ι) : ℕ := ⌊(N : ℝ) * a i⌋₊
  have hfloor (i : ι) : (k i : ℝ) ≤ (N : ℝ) * a i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (ha i))
  have hceil (i : ι) : (N : ℝ) * a i ≤ (k i : ℝ) + 1 :=
    (Nat.lt_floor_add_one ((N : ℝ) * a i)).le
  have hsumk : (∑ i, k i) ≤ N := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfloor i)
    rw [← Finset.mul_sum, hsum, mul_one] at h
    exact_mod_cast h
  have hcard : N - (∑ i, k i) ≤ Fintype.card ι := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hceil i)
    rw [← Finset.mul_sum, hsum, mul_one, Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have hn : N ≤ (∑ i, k i) + Fintype.card ι := by exact_mod_cast h
    omega
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hcard
  let m (i : ι) := k i + if i ∈ s then 1 else 0
  refine ⟨m, ?_, ?_⟩
  · dsimp [m]
    rw [Finset.sum_add_distrib]
    have hh : (∑ i : ι, if i ∈ s then 1 else 0 : ℕ) = s.card := by simp
    rw [hh, hs]
    omega
  · intro i
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hdiv : (k i : ℝ) / N ≤ a i := (div_le_iff₀ hNr).mpr (by nlinarith [hfloor i])
    have hdiv' : a i ≤ ((k i : ℝ) + 1) / N :=
      (le_div_iff₀ hNr).mpr (by nlinarith [hceil i])
    dsimp [m]
    split_ifs with hi
    · rw [Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonpos (sub_nonpos.mpr hdiv')]
      rw [add_div] at *
      linarith
    · simp only [add_zero]
      rw [abs_of_nonneg (sub_nonneg.mpr hdiv)]
      rw [add_div] at hdiv'
      linarith
