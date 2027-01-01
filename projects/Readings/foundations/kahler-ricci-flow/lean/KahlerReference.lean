/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An exact form and the positive reference path

The first identity is the coefficient of the top wedge in a diagonal frame.
The next three results concern the change of background for the potential.
-/

namespace RicciFlow.Geometry.KahlerReference

/-- A trace-free diagonal form has nonpositive square after wedging with
the complementary power of the metric. The sum counts ordered pairs. -/
-- BEGIN READER primitive_square
theorem primitive_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (h : ∑ i, a i = 0) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j = -∑ i, (a i) ^ 2 := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  have he := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
  rw [h] at he
  rw [show ∑ j ∈ Finset.univ.erase i, a j = -a i by linarith]
  ring
-- END READER primitive_square

/-- Interpolation preserves a common lower bound, also at both endpoints. -/
-- BEGIN READER reference_bound
theorem reference_bound {T t a b m : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (he : t ≤ T)
    (ha : m ≤ a) (hb : m ≤ b) :
    m ≤ (1 - t / T) * a + (t / T) * b := by
  have hl : 0 ≤ 1 - t / T := sub_nonneg.mpr ((div_le_one hT).mpr he)
  have hr : 0 ≤ t / T := by positivity
  calc
    m = (1 - t / T) * m + (t / T) * m := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hl)
      (mul_le_mul_of_nonneg_left hb hr)
-- END READER reference_bound

/-- Replacing the reference line and subtracting the same potential
correction preserves the total form. Here D represents ddᶜ. -/
-- BEGIN READER reference_change
theorem reference_change {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (D : V →ₗ[ℝ] W) (ω ρ : W) (u φ : V)
    {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (1 - t / T) • ω + (t / T) • (ω - (2 * T) • ρ + D u) +
      D (φ - (t / T) • u) = ω - (2 * t) • ρ + D φ := by
  rw [map_sub, map_smul, smul_add, smul_sub, smul_smul,
    show t / T * (2 * T) = 2 * t by field_simp]
  module
-- END READER reference_change

/-- At a fixed point the change of potential subtracts u/T from the
time derivative, including the right derivative at the initial time. -/
-- BEGIN READER reference_velocity
theorem reference_velocity {f : ℝ → ℝ} {v t T : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f v s t) (u : ℝ) :
    HasDerivWithinAt (fun r => f r - (r / T) * u) (v - u / T) s t := by
  have hd := hf.sub (((hasDerivWithinAt_id t s).mul_const T⁻¹).mul_const u)
  simp only [id_eq, one_mul] at hd
  rw [div_eq_mul_inv u, mul_comm u]
  simpa only [div_eq_mul_inv] using! hd
-- END READER reference_velocity

end RicciFlow.Geometry.KahlerReference
