/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting directions detected by heat

The matrix estimates hold for arbitrary rectangular frames. The remaining
inequalities take numerical bounds from the heat estimates as hypotheses.
In particular there are no convergence assumptions hidden in the rank lemma.
-/

namespace RicciFlow.Bamler.HeatCoordinates

open Matrix
variable {k n : Type*} [Fintype k] [Fintype n]

/-- A trace of squares does not depend on which side of a rectangular frame we use. -/
-- BEGIN READER exchange
theorem exchange (A : Matrix k n ℝ) :
    (A * Aᵀ * (A * Aᵀ)).trace = (Aᵀ * A * (Aᵀ * A)).trace := by
  rw [Matrix.mul_assoc A Aᵀ, trace_mul_comm A]
  simp only [Matrix.mul_assoc]
-- END READER exchange

/-- Frame error relative to the identity remembers the difference in dimensions. -/
-- BEGIN READER two_errors
theorem two_errors [DecidableEq k] [DecidableEq n] (A : Matrix k n ℝ) :
    ((A * Aᵀ - 1)ᵀ * (A * Aᵀ - 1)).trace =
      ((Aᵀ * A - 1)ᵀ * (Aᵀ * A - 1)).trace +
        (Fintype.card k : ℝ) - Fintype.card n := by
  simp only [transpose_sub, transpose_one, transpose_mul, transpose_transpose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, trace_sub,
    trace_one, exchange A, trace_mul_comm A Aᵀ]
  ring
-- END READER two_errors

/-- Each missing direction costs at least one unit of squared error. -/
-- BEGIN READER missing_directions
theorem missing_directions [DecidableEq k] (A : Matrix k n ℝ) :
    (Fintype.card k : ℝ) - Fintype.card n ≤
      ((A * Aᵀ - 1)ᵀ * (A * Aᵀ - 1)).trace := by
  classical
  have aux (B : Matrix n n ℝ) : 0 ≤ (Bᵀ * B).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [two_errors]
  linarith [aux (Aᵀ * A - 1)]
-- END READER missing_directions

/-- Mean square has a unique minimum unless the two centers agree. -/
-- BEGIN READER center
theorem center (m e c : ℝ) :
    e - m ^ 2 + (m - c) ^ 2 = e - 2 * c * m + c ^ 2 := by
  ring
-- END READER center

/-- A positive increment of the averaged Gram matrix controls either entry. -/
-- BEGIN READER gram_change
theorem gram_change (a b c : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ^ 2 ≤ a * b) :
    c ^ 2 ≤ a := by
  nlinarith
-- END READER gram_change

/-- Sum the spatial and temporal contributions over all pairs. -/
-- BEGIN READER gram_sum
theorem gram_sum (d : k → ℝ) (s t : k → k → ℝ)
    (hs : ∀ i j, s i j ≤ 2 * (d i + d j)) (ht : ∀ i j, t i j ≤ d i) :
    ∑ i, ∑ j, (s i j + t i j) ≤ 5 * (Fintype.card k : ℝ) * ∑ i, d i := by
  calc
    _ ≤ ∑ i, ∑ j, (2 * (d i + d j) + d i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => add_le_add (hs i j) (ht i j)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
      ring
-- END READER gram_sum

/-- Combine two variances, allowing a small deficit on the diagonal. -/
-- BEGIN READER condition_variance
theorem condition_variance (s t b c d : ℝ) (hst : s ≤ t) (htb : t ≤ b)
    (hc : c ≤ 1) (hd : 1 - c ≤ d) :
    |(b - t) + (t - s) * c - (b - s)| ≤ (b - s) * d := by
  rw [abs_of_nonpos (by nlinarith : (b - t) + (t - s) * c - (b - s) ≤ 0)]
  nlinarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hst),
    mul_nonneg (sub_nonneg.mpr htb) (by linarith : 0 ≤ d)]
-- END READER condition_variance

/-- Two half-edges that meet at a common parent introduce a small error
when a product is replaced by the product of the conditional expectations. -/
-- BEGIN READER two_factors
theorem two_factors (a b x y : ℝ) (ha : |a| ≤ 1) (hy : |y| ≤ 1) :
    |a * b - x * y| ≤ |a - x| + |b - y| := by
  calc
    _ = |(a - x) * y + a * (b - y)| := by congr 1; ring
    _ ≤ |(a - x) * y| + |a * (b - y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy)
        (mul_le_of_le_one_left (abs_nonneg _) ha)
-- END READER two_factors

/-- Pay for the displacement of the root relative to independent endpoints. -/
-- BEGIN READER root_cost
theorem root_cost (r h H D : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ H * h)
    (hd : D ^ 2 ≤ (2 * r) ^ 2 + H * h) : D ≤ 2 * r + Real.sqrt (H * h) := by
  nlinarith [Real.sq_sqrt hh, Real.sqrt_nonneg (H * h),
    mul_nonneg hr (Real.sqrt_nonneg (H * h))]
-- END READER root_cost

/-- Optimize the smoothing scale in the comparison of signs. -/
-- BEGIN READER smoothing
theorem smoothing (r e : ℝ) (hr : 0 < r) (he : e ≤ r ^ 3) :
    r + e / r ^ 2 ≤ 2 * r := by
  have : e / r ^ 2 ≤ r := (div_le_iff₀ (by positivity : 0 < r ^ 2)).2 (by
    nlinarith)
  linarith
-- END READER smoothing

/-- Control all mixed terms by the sum of the squares on the diagonal. -/
-- BEGIN READER cross
theorem cross (x : k → ℝ) :
    (∑ i, |x i|) ^ 2 ≤ (Fintype.card k : ℝ) * ∑ i, (x i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : k => (1 : ℝ))
    (fun i => |x i|)
-- END READER cross

/-- A covariance lower bound converts a trace error to a relative error. -/
-- BEGIN READER relative_error
theorem relative_error (E V X d c : ℝ) (hv : 0 < V) (hc : 0 < c) (hd : 0 ≤ d)
    (hl : c * X ≤ V) (he : E ≤ V + d * X) : E / V ≤ 1 + d / c := by
  rw [div_le_iff₀ hv, add_mul, one_mul, div_mul_eq_mul_div]
  have : d * X ≤ d * V / c := (le_div_iff₀ hc).2 (by
    nlinarith [mul_le_mul_of_nonneg_left hl hd])
  linarith
-- END READER relative_error

/-- A quantitative dimension test from a bound for the mean frame error. -/
-- BEGIN READER count
theorem count (p q : ℕ) (V S : ℝ) (ht : (p : ℝ) - q ≤ V + S)
    (h : V + S < 1) : p ≤ q := by
  have hp : (p : ℝ) < (q : ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hp)
-- END READER count

/-- Computing the error probability from the conditional success probability. -/
-- BEGIN READER decision
theorem decision (p : ℝ) (hl : 0 ≤ p) (hh : p ≤ 1) :
    min p (1 - p) ≤ 2 * (p - p ^ 2) := by
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith
-- END READER decision

/-- A bounded martingale uses at most one unit of squared increments in mean.
Here each increment has been evaluated as the difference of two second moments. -/
-- BEGIN READER partition
theorem partition (m : ℕ) (u : ℕ → ℝ) (hu : 0 ≤ u 0) (hp : u m ≤ 1) :
    ∑ i ∈ Finset.range m, (u (i + 1) - u i) ≤ 1 := by
  rw [Finset.sum_range_sub]
  linarith
-- END READER partition

end RicciFlow.Bamler.HeatCoordinates
