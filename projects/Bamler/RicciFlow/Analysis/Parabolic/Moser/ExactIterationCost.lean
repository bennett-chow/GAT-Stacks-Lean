/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Iteration

/-! # Exact L2 Moser constants and their radius-gap exponents -/
noncomputable section
open DifferentialGeometry.Analysis.Parabolic.Moser
namespace RicciFlow.Analysis.Parabolic

/-- The complete summable L2 Moser cost has explicit logarithmic coefficients.
The exponent dimension is independent of the geometric dimension. -/
theorem l2_moser_cost_sum (n : ℕ) [NeZero n] (B A : ℝ) :
    (∑' k, moserIterationCost (parabolicMoserDecay n)
      ((parabolicMoserDecay n * Real.log B + Real.log A) / 2)
      (Real.log 16 / 2) k) =
    (n : ℝ) / 4 * Real.log B + ((n : ℝ) + 2) / 4 * Real.log A +
      ((n : ℝ) * ((n : ℝ) + 2) / 8) * Real.log 16 := by
  rw [tsum_moserIterationCost (parabolicMoserDecay_pos n).le
    (parabolicMoserDecay_lt_one n), one_sub_parabolicMoserDecay]
  dsimp only [parabolicMoserDecay]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The exact L2 Moser multiplier exposes its radius-cost power and its
Sobolev-volume power, permitting scale-aware L2-to-L1 absorption. -/
theorem l2_moser_cost_factor (n : ℕ) [NeZero n] {B A : ℝ} (hB : 0 < B) (hA : 0 < A) :
    Real.exp (∑' k, moserIterationCost (parabolicMoserDecay n)
      ((parabolicMoserDecay n * Real.log B + Real.log A) / 2)
      (Real.log 16 / 2) k) =
    B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8) := by
  rw [l2_moser_cost_sum]
  rw [Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hB,
    Real.rpow_def_of_pos hA, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16)]
  simp only [mul_comm]

end RicciFlow.Analysis.Parabolic
