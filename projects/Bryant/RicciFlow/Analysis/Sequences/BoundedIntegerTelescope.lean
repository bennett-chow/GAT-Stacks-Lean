/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.Linarith

/-! # Summability from a bounded integer telescope -/
noncomputable section
open scoped BigOperators
namespace RicciFlow.Analysis.Sequences

/-- A nonnegative sequence dominated by successive increments of a potential
between zero and B is summable over all integers, with sum at most B. -/
theorem summable_of_bounded_integer_telescope {a F : ℤ → ℝ} {B : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hF : ∀ k, 0 ≤ F k ∧ F k ≤ B)
    (hstep : ∀ k, a k ≤ F (k + 1) - F k) :
    Summable a ∧ (∑' k, a k) ≤ B := by
  have hsum (s : Finset ℤ) : ∑ k ∈ s, a k ≤ B := by
    obtain ⟨N, hN⟩ := (s.image Int.natAbs).exists_nat_subset_range
    have hsub : s ⊆ Finset.Ico (-(N : ℤ)) N := by
      intro k hk
      have habs : k.natAbs < N := Finset.mem_range.mp (hN (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
      have hupper : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      have hlower : -k ≤ ((-k).natAbs : ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at hlower
      exact Finset.mem_Ico.mpr (by omega)
    have htel : (∑ k ∈ Finset.Ico (-(N : ℤ)) N, (F (k + 1) - F k)) =
        F N - F (-(N : ℤ)) := by
      have he : (∑ k ∈ Finset.Ico (-(N : ℤ)) N, (F (k + 1) - F k)) =
          -(∑ k ∈ Finset.Ico (-(N : ℤ)) N, (F k - F (k + 1))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        exact (neg_sub _ _).symm
      rw [he, Finset.sum_Ico_int_sub]
      exact neg_sub _ _
    calc
      _ ≤ ∑ k ∈ Finset.Ico (-(N : ℤ)) N, a k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => ha k)
      _ ≤ ∑ k ∈ Finset.Ico (-(N : ℤ)) N, (F (k + 1) - F k) :=
        Finset.sum_le_sum (fun k _ => hstep k)
      _ = F N - F (-(N : ℤ)) := htel
      _ ≤ B := sub_le_self _ (hF _).1 |>.trans (hF _).2
  exact ⟨summable_of_sum_le ha hsum, Real.tsum_le_of_sum_le ha hsum⟩

end RicciFlow.Analysis.Sequences
