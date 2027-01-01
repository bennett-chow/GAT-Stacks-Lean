/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two traces and the scalar curvature barrier

We work with the positive relative eigenvalues in one Hermitian tangent space.
The last two estimates are the scalar steps in the maximum principle argument.
-/

namespace RicciFlow.Geometry.KahlerBounds

/-- Bound a single eigenvalue by the determinant and the inverse trace.
With the reciprocal list this gives the corresponding lower bound. -/
-- BEGIN READER trace_to_entry
theorem trace_to_entry {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) (i : ι) :
    a i ≤ (∏ j, a j) * (∑ j, (a j)⁻¹) ^ (Fintype.card ι - 1) := by
  classical
  let s := Finset.univ.erase i
  have hc : s.card = Fintype.card ι - 1 := by
    simp [s, Finset.card_erase_of_mem]
  have hp : 0 < ∏ j ∈ s, a j := Finset.prod_pos fun j _ => ha j
  have hb (j : ι) : (a j)⁻¹ ≤ ∑ k, (a k)⁻¹ :=
    Finset.single_le_sum (f := fun k => (a k)⁻¹)
      (fun k _ => (inv_pos.mpr (ha k)).le) (Finset.mem_univ j)
  have he : (∏ j, a j) = a i * ∏ j ∈ s, a j :=
    (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
  calc
    a i = (∏ j, a j) * ∏ j ∈ s, (a j)⁻¹ := by
      rw [he, Finset.prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    _ ≤ (∏ j, a j) * ∏ _j ∈ s, (∑ k, (a k)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun j _ => (inv_pos.mpr (ha j)).le) (fun j _ => hb j))
        (Finset.prod_pos (fun j _ => ha j)).le
    _ = _ := by rw [Finset.prod_const, hc]
-- END READER trace_to_entry

/-- Once the derivative square is bounded by H times the negative term Q,
the chain rule for log H removes both terms. -/
-- BEGIN READER log_trace
theorem log_trace {H Q D B Z : ℝ} (hH : 0 < H) (hD : D ≤ H * Q)
    (hZ : Z ≤ -2 * Q + B * H) :
    Z / H + 2 * D / H ^ 2 ≤ B := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hZ hH.le]
-- END READER log_trace

/-- Smooth the curvature norm before using the scalar maximum principle.
F is the regularized norm, U the squared norm and N the squared derivative norm. -/
-- BEGIN READER regularized_norm
theorem regularized_norm {F U N C Z D : ℝ} (hF : 0 < F) (hF2 : F ^ 2 = 1 + U)
    (hN : 0 ≤ N) (hD : D ≤ 4 * U * N)
    (hZ : Z ≤ -2 * N + 2 * C * U * F) :
    Z / (2 * F) + D / (4 * F ^ 3) ≤ C * U := by
  have hz := mul_le_mul_of_nonneg_right hZ (sq_nonneg F)
  have hn := congrArg (fun x : ℝ => x * N) hF2
  field_simp
  linarith
-- END READER regularized_norm

end RicciFlow.Geometry.KahlerBounds
