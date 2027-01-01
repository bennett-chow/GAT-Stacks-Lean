/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TwoPointFlow

/-!
# Elementary bounds for the two-point flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.50
(arXiv 2008.09298v2: the unlabelled example after `Ex_not_Hausdorff`).

* `dist_le_abs`, `dist_le`, `edist_le`: the two-point slice `{-D/2, D/2}` has diameter `|D|`.
* `weight_antitone`: for `C ≥ 0` the weight `1/2 + 1/2 exp(-C τ / D²)` that the backward kernel
  gives to the starting point is antitone in the elapsed time `τ`.
-/

open Set

namespace Bamler.TwoPointFlow

variable {D : ℝ}

/-- Any two points of the two-point slice are at distance at most `|D|`. -/
theorem dist_le_abs (x y : Slice D) : dist x y ≤ |D| := by
  rcases eq_or_eq_swap x y with rfl | rfl
  · rw [dist_self]
    exact abs_nonneg D
  · rw [Subtype.dist_eq, coe_swap, Real.dist_eq, sub_neg_eq_add, ← two_mul, abs_mul, abs_coe,
      abs_two]
    linarith

/-- For `D ≥ 0`, any two points of the two-point slice are at distance at most `D`. -/
theorem dist_le (hD : 0 ≤ D) (x y : Slice D) : dist x y ≤ D :=
  (dist_le_abs x y).trans_eq (abs_of_nonneg hD)

/-- For `D ≥ 0`, any two points of the two-point slice are at extended distance at most `D`. -/
theorem edist_le (hD : 0 ≤ D) (x y : Slice D) : edist x y ≤ ENNReal.ofReal D := by
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_le hD x y)

/-- For `C ≥ 0` the weight of the starting point decreases with the elapsed time. -/
theorem weight_antitone {C : ℝ} (hC : 0 ≤ C) : Antitone (weight C D) := by
  intro τ₁ τ₂ hτ
  have h : -(C * τ₂) / D ^ 2 ≤ -(C * τ₁) / D ^ 2 :=
    div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left hτ hC)) (sq_nonneg D)
  have := Real.exp_le_exp.mpr h
  rw [weight, weight]
  linarith

end Bamler.TwoPointFlow
