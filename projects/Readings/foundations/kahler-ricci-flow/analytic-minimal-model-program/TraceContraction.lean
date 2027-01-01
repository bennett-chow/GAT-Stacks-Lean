/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exceptional curvature term at a trace maximum

Write tᵢ for the squared singular values of the identity from the
solution metric into the fixed metric. Put T = ∑ tᵢ. The corrected
exceptional Hessian has nonnegative diagonal in the solution frame.
The correction is needed before comparing the two contractions.
-/

namespace Real

variable {ι : Type*} [Fintype ι] {t p r b : ι → ℝ} {T C B L K c N : ℝ}

/-- A positive diagonal can be weighted by tᵢ/T without increasing
its sum. Multiplying through by T also covers the zero trace. -/
theorem trace_contraction (ht : ∀ i, 0 ≤ t i) (total : ∑ i, t i = T)
    (corr : ∀ i, 0 ≤ C * t i + p i) :
    ∑ i, t i * (C * t i + p i) ≤ T * (C * T + ∑ i, p i) := by
  calc
    _ ≤ ∑ i, T * (C * t i + p i) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (corr i)
      rw [← total]
      exact Finset.single_le_sum (f := t) (fun j _ => ht j) (Finset.mem_univ i)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, total]

/-- The domain Ricci bound and the target curvature bound contribute
with opposite signs in the dual tensor formula. -/
theorem corrected_curvature_sum (ht : ∀ i, 0 ≤ t i) (total : ∑ i, t i = T)
    (corr : ∀ i, 0 ≤ C * t i + p i)
    (ric : ∀ i, -L - (C * t i + p i) ≤ r i) (target : ∀ i, b i ≤ B * T) :
    T * (-L - (C + B) * T - ∑ i, p i) ≤ ∑ i, t i * (r i - b i) := by
  have debt := trace_contraction ht total corr
  calc
    _ ≤ (∑ i, t i) * (-L - B * T) - ∑ i, t i * (C * t i + p i) := by
      rw [total]
      linarith
    _ ≤ _ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [ric i, target i]) (ht i)

/-- The divisor terms cancel in the maximum principle. A margin of
one in Kc leaves an upper bound independent of the contact point. -/
theorem trace_at_maximum (ht : ∀ i, 0 ≤ t i) (total : ∑ i, t i = T) (pos : 0 < T)
    (corr : ∀ i, 0 ≤ C * t i + p i)
    (ric : ∀ i, -L - (C * t i + p i) ≤ r i) (target : ∀ i, b i ≤ B * T)
    (margin : C + B + 1 ≤ K * c)
    (test : (∑ i, t i * (r i - b i)) / T + ((∑ i, p i) + K * (c * T - N)) ≤ 0) :
    T ≤ L + K * N := by
  have lower : -L - (C + B) * T - ∑ i, p i ≤ (∑ i, t i * (r i - b i)) / T := by
    rw [le_div_iff₀ pos, mul_comm]
    exact corrected_curvature_sum ht total corr ric target
  linarith [mul_le_mul_of_nonneg_right margin pos.le]

end Real
