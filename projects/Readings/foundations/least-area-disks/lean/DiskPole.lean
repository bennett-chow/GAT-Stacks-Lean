/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Moving the pole of the unit disk

A conformal disk coordinate sending a prescribed point to zero.
The boundary speed measures both the change of angle and the change of
logarithmic radius. Here we compute the complex derivative and its action
on a tangent vector. The interpretation using harmonic functions is in the text.
-/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace RicciFlow.Geometry.DiskPole

/-- The fractional linear coordinate with zero at a. -/
def move (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

private theorem denominator {a z : ℂ} (ha : normSq a < 1) (hz : normSq z ≤ 1) :
    1 - conj a * z ≠ 0 := by
  have h : normSq (conj a * z) < 1 := by
    rw [normSq_mul, normSq_conj]
    exact (mul_le_of_le_one_right (normSq_nonneg a) hz).trans_lt ha
  intro he
  rw [← sub_eq_zero.mp he, normSq_one] at h
  exact (lt_irrefl (1 : ℝ)) h

/-- The defect in the squared radius. In particular the rim maps to the rim. -/
-- BEGIN READER radius_defect
theorem radius_defect {a z : ℂ} (ha : normSq a < 1) (hz : normSq z ≤ 1) :
    1 - normSq (move a z) =
      (1 - normSq a) * (1 - normSq z) / normSq (1 - conj a * z) := by
  have h : normSq (1 - conj a * z) - normSq (z - a) =
      (1 - normSq a) * (1 - normSq z) := by
    rw [normSq_sub, normSq_sub, normSq_one, normSq_mul, normSq_conj,
      one_mul, conj_re, mul_comm z (conj a)]
    ring
  have hn := (normSq_pos.mpr (denominator ha hz)).ne'
  rw [move, normSq_div, ← h, sub_div, div_self hn]
-- END READER radius_defect

/-- At a boundary point z the derivative sends the unit tangent Iz to a
strictly positive multiple of the unit tangent at the image. -/
-- BEGIN READER boundary_speed
theorem boundary_speed {a z : ℂ} (ha : normSq a < 1) (hz : normSq z = 1) :
    normSq (move a z) = 1 ∧
    0 < (1 - normSq a) / normSq (z - a) ∧
    deriv (move a) z * (I * z) =
      (((1 - normSq a) / normSq (z - a) : ℝ) : ℂ) * (I * move a z) := by
  have hza : z - a ≠ 0 := sub_ne_zero.mpr fun e =>
    ha.ne (e ▸ hz)
  have hp := normSq_pos.mpr hza
  have hd := denominator ha hz.le
  refine ⟨?_, div_pos (sub_pos.mpr ha) hp, ?_⟩
  · have he := radius_defect ha hz.le
    rw [hz, sub_self, mul_zero, zero_div] at he
    exact (sub_eq_zero.mp he).symm
  have hder : HasDerivAt (move a) ((1 - (normSq a : ℂ)) / (1 - conj a * z) ^ 2) z := by
    have num : HasDerivAt (fun x : ℂ => x - a) 1 z := (hasDerivAt_id' z).sub_const a
    have den : HasDerivAt (fun x : ℂ => 1 - conj a * x) (-(conj a * 1)) z :=
      HasDerivAt.const_sub 1 ((hasDerivAt_id' z).const_mul (conj a))
    have hn : 1 * (1 - conj a * z) - (z - a) * (-(conj a * 1)) =
        1 - (normSq a : ℂ) := by
      rw [← mul_conj]
      ring
    rw [← hn]
    exact num.fun_div den hd
  have hr : z * (normSq (z - a) : ℂ) = (z - a) * (1 - conj a * z) := by
    have hu : z * conj z = 1 := by rw [mul_conj, hz, ofReal_one]
    rw [← mul_conj, map_sub, ← mul_assoc, mul_comm z (z - a), mul_assoc, mul_sub,
      hu, mul_comm z (conj a)]
  rw [hder.deriv, ofReal_div, move]
  have hn : (normSq (z - a) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [ofReal_sub, ofReal_one]
  field_simp
  linear_combination (1 - (normSq a : ℂ)) * hr
-- END READER boundary_speed

end RicciFlow.Geometry.DiskPole
