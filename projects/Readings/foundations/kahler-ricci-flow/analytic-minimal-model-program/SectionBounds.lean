/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DivisorCorrection

/-! # The size of the positive correction away from the divisors -/

open Filter Set
open scoped Topology

namespace Real

variable {X : Type*} [TopologicalSpace X] {d : ℕ} {t : Fin d → X → ℝ}
  {δ : ℕ → ℝ} {M m : ℝ} {S : Set X}

/-- One upper bound on the whole space, one lower bound on a regular
set. Neither estimate deteriorates as the smoothing parameter vanishes. -/
theorem correction_bounds (a : Fin d → ℝ) (hm : 0 < m)
    (ht : ∀ i, Continuous (t i)) (size : ∀ i x, t i x ∈ Icc 0 M)
    (away : ∀ i, ∀ x ∈ S, m ≤ t i x) (scale : ∀ j, δ j ∈ Ioc 0 1) :
    let P := fun j => divisorCorrection a (fun i x => log (t i x + δ j))
    ∃ V D : ℝ, ∀ j, Continuous (P j) ∧ (∀ x, P j x ≤ V) ∧ ∀ x ∈ S, -D ≤ P j x := by
  refine ⟨∑ i, max (a i) 0 * log (M + 1), -(∑ i, max (a i) 0 * log m), ?_⟩
  intro j
  have pos (i x) := add_pos_of_nonneg_of_pos (size i x).1 (scale j).1
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul
    (((ht i).add continuous_const).log fun x => (pos i x).ne'), ?_, ?_⟩
  · exact fun x => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (log_le_log (pos i x) (add_le_add (size i x).2 (scale j).2)) (le_max_right _ _)
  · intro x hx
    rw [neg_neg]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (log_le_log hm ((away i x hx).trans (le_add_of_nonneg_right (scale j).1.le)))
      (le_max_right _ _)

end Real
