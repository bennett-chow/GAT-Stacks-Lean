/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # Sharp weighted finite-sum Cauchy-Schwarz inequalities

A distinguished scalar component and a nonnegative weighted finite block.
The rectangular column-sum form supplies the sharp algebra in the Bobkov
interpolation argument. Zero weights and empty finite sets are permitted.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped BigOperators
namespace Finset
/-- Weighted Cauchy-Schwarz with one distinguished scalar component. -/
theorem sq_add_mul_sum_mul_le {ι : Type*} (J : Finset ι)
    (v w : ι → ℝ) (a c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (a * c + b * ∑ i ∈ J, v i * w i) ^ 2 ≤
      (a ^ 2 + b * ∑ i ∈ J, v i ^ 2) *
        (c ^ 2 + b * ∑ i ∈ J, w i ^ 2) := by
  have hcs := sum_mul_sq_le_sq_mul_sq J v w
  have he : (∑ i ∈ J, (a * w i - c * v i) ^ 2) =
      a ^ 2 * (∑ i ∈ J, w i ^ 2) + c ^ 2 * (∑ i ∈ J, v i ^ 2) -
        2 * a * c * (∑ i ∈ J, v i * w i) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hn := sum_nonneg (fun i (_ : i ∈ J) => sq_nonneg (a * w i - c * v i))
  rw [he] at hn
  nlinarith [mul_nonneg hb hn,mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hcs)]

/-- Sharp column-sum estimate behind the Bobkov gradient calculation. -/
theorem sum_sq_add_mul_sum_mul_le {ι κ : Type*} (J : Finset ι) (L : Finset κ)
    (v : ι → ℝ) (w : κ → ℝ) (H : ι → κ → ℝ) (a d : ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    (∑ j ∈ L, (a * d * w j + b * ∑ i ∈ J, v i * H i j) ^ 2) ≤
      (a ^ 2 + b * ∑ i ∈ J, v i ^ 2) *
        (d ^ 2 * (∑ j ∈ L, w j ^ 2) + b * ∑ j ∈ L, ∑ i ∈ J, H i j ^ 2) := by
  calc
    _ ≤ ∑ j ∈ L, (a ^ 2 + b * ∑ i ∈ J, v i ^ 2) *
        ((d * w j) ^ 2 + b * ∑ i ∈ J, H i j ^ 2) := by
      apply sum_le_sum
      intro j _
      simpa only [mul_assoc] using sq_add_mul_sum_mul_le J v (fun i => H i j) a (d * w j) hb
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
      congr 1
      simp_rw [mul_pow,← mul_sum]
end Finset
