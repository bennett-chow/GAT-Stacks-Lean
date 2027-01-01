/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-! # Strong bounds for shifted sublinear recurrences -/
noncomputable section
open scoped BigOperators
namespace RicciFlow.Analysis.Sequences

/-- Summing a shifted sublinear recurrence gives its strong summability bound,
including the zero sequence. The two shifts preserve the full integer index set. -/
theorem tsum_power_le_of_shifted_recurrence {b e : ℤ → ℝ} {K θ : ℝ}
    (hb : ∀ k, 0 ≤ b k) (he : ∀ k, 0 ≤ e k) (hK : 0 ≤ K)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hbs : Summable b) (hes : Summable e)
    (hrec : ∀ k : ℤ, b (k + 1) ≤ K * b (k - 1) ^ θ * e k) :
    (∑' k, b k) ^ (1 - θ) ≤ K * ∑' k, e k := by
  let B := ∑' k, b k
  have hB : 0 ≤ B := tsum_nonneg hb
  have hpoint (k : ℤ) : b (k + 1) ≤ K * B ^ θ * e k := by
    apply (hrec k).trans
    apply mul_le_mul_of_nonneg_right _ (he k)
    apply mul_le_mul_of_nonneg_left _ hK
    exact Real.rpow_le_rpow (hb (k - 1)) (hbs.le_tsum (k - 1) (fun i _ => hb i)) hθ0
  have hshift : Summable (fun k : ℤ => b (k + 1)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hbs
  have hsum := hshift.tsum_le_tsum hpoint (hes.mul_left (K * B ^ θ))
  have hshiftEq : (∑' k : ℤ, b (k + 1)) = ∑' k, b k :=
    (Equiv.addRight (1 : ℤ)).tsum_eq b
  rw [hshiftEq, tsum_mul_left] at hsum
  change B ≤ K * B ^ θ * ∑' k, e k at hsum
  by_cases hz : B = 0
  · simp only [B] at hz
    rw [hz, Real.zero_rpow (by linarith : 1 - θ ≠ 0)]
    exact mul_nonneg hK (tsum_nonneg he)
  · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hz)
    change B ^ (1 - θ) ≤ _
    rw [Real.rpow_one_sub' hB (by linarith : 1 - θ ≠ 0)]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hBp θ)).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsum

end RicciFlow.Analysis.Sequences
