/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Dimension-explicit finite square-root product sums -/
set_option autoImplicit false
open scoped BigOperators
namespace Real
/-- Sum the two mixed products without losing more than twice the index cardinality. -/
theorem sum_sum_sqrt_mul_add_le {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, ∑ j, (sqrt (a i) * sqrt (b j) + sqrt (b i) * sqrt (a j))) ≤
      2 * (Fintype.card ι : ℝ) * sqrt (∑ i, a i) * sqrt (∑ i, b i) := by
  have hA := sum_sqrt_mul_sqrt_le (s := Finset.univ) ha (fun _ => (by norm_num : (0:ℝ) ≤ 1))
  have hB := sum_sqrt_mul_sqrt_le (s := Finset.univ) hb (fun _ => (by norm_num : (0:ℝ) ≤ 1))
  simp only [sqrt_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hA hB
  have hh := mul_le_mul hA hB (Finset.sum_nonneg (fun i _ => sqrt_nonneg _))
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  have hk : sqrt (Fintype.card ι : ℝ) * sqrt (Fintype.card ι : ℝ) = Fintype.card ι :=
    mul_self_sqrt (Nat.cast_nonneg _)
  have hc : (sqrt (∑ i, a i) * sqrt (Fintype.card ι : ℝ)) *
      (sqrt (∑ i, b i) * sqrt (Fintype.card ι : ℝ)) =
      (Fintype.card ι : ℝ) * sqrt (∑ i, a i) * sqrt (∑ i, b i) := by
    calc
      _ = (sqrt (Fintype.card ι : ℝ) * sqrt (Fintype.card ι : ℝ)) *
          sqrt (∑ i, a i) * sqrt (∑ i, b i) := by ring
      _ = _ := by rw [hk]
  rw [hc] at hh
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith only [hh]
end Real
