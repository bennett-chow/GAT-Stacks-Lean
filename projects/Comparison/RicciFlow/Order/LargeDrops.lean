/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ENat.SuccOrder

/-!
# Counting drops of a bounded monotone sequence

Each adjacent drop contributes to at most `k` windows of length `k`.
This gives finite counting bounds for dyadic volume ratios.
-/

open Finset

private theorem sum_range_window_sub_le {f : ℕ → ℝ} (hf : Antitone f)
    {L : ℝ} (hL : ∀ i, L ≤ f i) (k N : ℕ) :
    ∑ i ∈ range N, (f i - f (i + k)) ≤ k * (f 0 - L) := by
  have hwindow (i : ℕ) : f i - f (i + k) =
      ∑ j ∈ range k, (f (i + j) - f (i + j + 1)) := by
    simpa only [Nat.add_zero, Nat.add_assoc] using
      (sum_range_sub' (fun j => f (i + j)) k).symm
  calc
    _ = ∑ j ∈ range k, ∑ i ∈ range N, (f (i + j) - f (i + j + 1)) := by
      simp_rw [hwindow]
      exact sum_comm
    _ ≤ ∑ _j ∈ range k, (f 0 - L) := by
      apply sum_le_sum
      intro j _
      have hj := sum_range_sub' (fun i => f (j + i)) N
      have hsum : ∑ i ∈ range N, (f (i + j) - f (i + j + 1)) = f j - f (j + N) := by
        simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj
      rw [hsum]
      exact sub_le_sub (hf (Nat.zero_le j)) (hL _)
    _ = _ := by simp [mul_sub]

/-- There are at most `⌊k * (f 0 - L) / ε⌋₊` starting indices for which an
antitone sequence bounded below by `L` drops by at least `ε` in `k` steps. -/
theorem Antitone.encard_large_drops_le {f : ℕ → ℝ} (hf : Antitone f)
    {L ε : ℝ} (hL : ∀ i, L ≤ f i) (hε : 0 < ε) (k : ℕ) :
    {i : ℕ | ε ≤ f i - f (i + k)}.encard ≤ (⌊(k : ℝ) * (f 0 - L) / ε⌋₊ : ℕ) := by
  classical
  let B := ⌊(k : ℝ) * (f 0 - L) / ε⌋₊
  by_contra! h
  have hbig : ((B + 1 : ℕ) : ℕ∞) ≤ {i : ℕ | ε ≤ f i - f (i + k)}.encard := by
    simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_add_one_le_iff.mpr h
  obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq hbig
  have hfin := Set.finite_of_encard_eq_coe hcard
  let S := hfin.toFinset
  let N := S.sup id + 1
  have hsub : S ⊆ range N := fun i hi => mem_range.mpr <|
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hbudget : (S.card : ℝ) * ε ≤ k * (f 0 - L) := calc
    _ = ∑ _i ∈ S, ε := by simp
    _ ≤ ∑ i ∈ S, (f i - f (i + k)) := by
      exact sum_le_sum fun i hi => ht ((hfin.mem_toFinset).mp hi)
    _ ≤ ∑ i ∈ range N, (f i - f (i + k)) := by
      exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        sub_nonneg.mpr (hf (Nat.le_add_right i k))
    _ ≤ _ := sum_range_window_sub_le hf hL k N
  have hle : S.card ≤ B := Nat.le_floor ((le_div_iff₀ hε).mpr hbudget)
  have hsize : S.card = B + 1 := by
    exact_mod_cast hfin.encard_eq_coe_toFinset_card.symm.trans hcard
  omega
