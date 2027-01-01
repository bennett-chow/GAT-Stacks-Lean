/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Counting large decrements of a bounded monotone sequence

Finite telescoping controls every finite collection of decrements. A positive
threshold then gives finiteness and the exact real cardinality bound, without
assuming convergence or writing a sum over an unproved finite exceptional set.
-/

open Finset Set

/-- Any finite collection of decrements is bounded by the total available decrease. -/
theorem Antitone.sum_sub_succ_le {f : ℕ → ℝ} (hf : Antitone f)
    {b : ℝ} (hb : ∀ n, b ≤ f n) (s : Finset ℕ) :
    ∑ i ∈ s, (f i - f (i + 1)) ≤ f 0 - b := by
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have ht := Finset.sum_range_sub' f N
  calc
    _ ≤ ∑ i ∈ range N, (f i - f (i + 1)) :=
      sum_le_sum_of_subset_of_nonneg hN (fun i _ _ => sub_nonneg.mpr (hf (Nat.le_succ i)))
    _ = f 0 - f N := ht
    _ ≤ f 0 - b := sub_le_sub_left (hb N) _

/-- A fixed positive decrement can occur only finitely often, with a quantitative bound. -/
theorem Antitone.finite_large_decrements {f : ℕ → ℝ} (hf : Antitone f)
    {b : ℝ} (hb : ∀ n, b ≤ f n) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ f i - f (i + 1)}.Finite ∧
      ({i | ε ≤ f i - f (i + 1)}.ncard : ℝ) ≤ (f 0 - b) / ε := by
  classical
  let S := {i | ε ≤ f i - f (i + 1)}
  have hcard (s : Finset ℕ) (hs : (s : Set ℕ) ⊆ S) :
      (s.card : ℝ) ≤ (f 0 - b) / ε := by
    apply (le_div_iff₀ hε).mpr
    calc
      (s.card : ℝ) * ε = ∑ _i ∈ s, ε := by simp
      _ ≤ ∑ i ∈ s, (f i - f (i + 1)) := sum_le_sum fun i hi => hs hi
      _ ≤ _ := hf.sum_sub_succ_le hb s
  have hfinite : S.Finite := by
    by_contra hi
    obtain ⟨N, hN⟩ := exists_nat_gt ((f 0 - b) / ε)
    obtain ⟨t, ht, htf, htc⟩ := Set.Infinite.exists_subset_ncard_eq hi N
    have hh := hcard htf.toFinset (by simpa using ht)
    rw [← Set.ncard_eq_toFinset_card t htf, htc] at hh
    exact (not_le_of_gt hN) hh
  refine ⟨hfinite, ?_⟩
  simpa only [← Set.ncard_eq_toFinset_card S hfinite] using
    hcard hfinite.toFinset (by simp)


open Finset
open scoped ENNReal

/-- A lower bound only at selected right endpoints suffices for their total
energy drop. The positive part also covers an empty selection. -/
theorem Antitone.sum_sub_succ_le_of_selected_lower_bound
    {f : ℕ → ℝ} (hf : Antitone f) (s : Finset ℕ) (b : ℝ)
    (hb : ∀ i ∈ s, b ≤ f (i + 1)) :
    ∑ i ∈ s, (f i - f (i + 1)) ≤ max (f 0 - b) 0 := by
  let g : ℕ → ℝ := fun i => max (f i) b
  have hg : Antitone g := fun i j hij => max_le_max (hf hij) le_rfl
  have heq : ∑ i ∈ s, (f i - f (i + 1)) = ∑ i ∈ s, (g i - g (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hbi := (hb i hi).trans (hf (Nat.le_succ i))
    simp only [g, max_eq_left hbi, max_eq_left (hb i hi)]
  rw [heq]
  have hh := hg.sum_sub_succ_le (fun i => le_max_right (f i) b) s
  simpa only [g, ← max_sub_sub_right, sub_self] using hh

/-- The infinite selected sum is controlled without an assumption that the
set of active scales is finite. -/
theorem Antitone.tsum_selected_sub_succ_le
    {f : ℕ → ℝ} (hf : Antitone f) (p : ℕ → Prop) [DecidablePred p]
    (b : ℝ) (hb : ∀ i, p i → b ≤ f (i + 1)) :
    (∑' i, if p i then ENNReal.ofReal (f i - f (i + 1)) else 0) ≤
      ENNReal.ofReal (max (f 0 - b) 0) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [← Finset.sum_filter]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · exact ENNReal.ofReal_le_ofReal
      (hf.sum_sub_succ_le_of_selected_lower_bound ((range N).filter p) b
        (fun i hi => hb i (Finset.mem_filter.mp hi).2))
  · intro i _
    exact sub_nonneg.mpr (hf (Nat.le_succ i))
