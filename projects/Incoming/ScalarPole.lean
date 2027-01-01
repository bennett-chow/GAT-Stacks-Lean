/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace MMPCheck

/-- A primitive whose derivative controls a regularized negative power. -/
def polePrimitive (ε x : ℝ) : ℝ := x * (x ^ 2 + ε) ^ (-(1 : ℝ) / 4)

private theorem pole_product {u z : ℝ} (hu : 0 ≤ u) (hz : 0 < z) (hs : u ^ 2 ≤ z) :
    u * z ^ (-(1 : ℝ) / 4) ≤ max 1 u := by
  rcases le_total z 1 with h | h
  · apply le_trans _ (le_max_left _ _)
    calc
      _ ≤ Real.sqrt z * z ^ (-(1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hs) (Real.rpow_nonneg hz.le _)
      _ ≤ 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz]
        exact Real.rpow_le_one hz.le h (by norm_num)
  · exact (mul_le_of_le_one_right hu
      (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num))).trans (le_max_right _ _)

/-- Both estimates hold uniformly as the regularization tends to zero. -/
theorem pole_primitive {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    DifferentiableAt ℝ (polePrimitive ε) x ∧ |polePrimitive ε x| ≤ 1 + |x| ∧
    (x ^ 2 + ε) ^ (-(1 : ℝ) / 4) ≤ 2 * deriv (polePrimitive ε) x := by
  have hx : 0 < x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hd : HasDerivAt (fun z : ℝ => z ^ 2 + ε) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const ε
  have h : HasDerivAt (polePrimitive ε)
      (1 * (x ^ 2 + ε) ^ (-(1 : ℝ) / 4) +
        x * (2 * x * (-(1 : ℝ) / 4) * (x ^ 2 + ε) ^ (-(1 : ℝ) / 4 - 1))) x :=
    (hasDerivAt_id' x).mul (hd.rpow_const (Or.inl hx.ne'))
  refine ⟨h.differentiableAt, ?_, ?_⟩
  · rw [polePrimitive, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    have hs : |x| ^ 2 ≤ x ^ 2 + ε := by rw [sq_abs]; exact le_add_of_nonneg_right hε.le
    exact (pole_product (abs_nonneg x) hx hs).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg x)) (le_add_of_nonneg_left zero_le_one))
  · rw [h.deriv]
    have he : (x ^ 2 + ε) ^ (-(1 : ℝ) / 4 - 1) * (x ^ 2 + ε) =
        (x ^ 2 + ε) ^ (-(1 : ℝ) / 4) := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    linarith only [he, mul_nonneg hε.le (Real.rpow_nonneg hx.le (-(1 : ℝ) / 4 - 1))]

/-- One derivative step in the inverse moment estimate. The two regularized
powers cancel the factor involving the directional derivative in the
weighted geometric mean. -/
theorem pole_step {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (h1 : ε ≤ 1) (x y : ℝ) :
    (x ^ 2 + ε) ^ (-(a / (1 + a) / 4)) ≤
      1 + (y ^ 2 + ε) ^ (-a) + 2 * y ^ 2 * deriv (polePrimitive ε) x := by
  have hx : 0 < x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hy : 0 < y ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  let t := a / (1 + a)
  have hden : 0 < 1 + a := add_pos one_pos ha
  have ht : 0 < t := div_pos ha hden
  have ht' : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hcancel : t + -a * (1 - t) = 0 := by
    dsimp only [t]
    field_simp
    ring
  let X := (y ^ 2 + ε) * (x ^ 2 + ε) ^ (-(1 : ℝ) / 4)
  let Y := (y ^ 2 + ε) ^ (-a)
  have hX : 0 ≤ X := mul_nonneg hy.le (Real.rpow_nonneg hx.le _)
  have hY : 0 ≤ Y := Real.rpow_nonneg hy.le _
  have e : X ^ t * Y ^ (1 - t) = (x ^ 2 + ε) ^ (-(t / 4)) := by
    dsimp only [X, Y]
    rw [Real.mul_rpow hy.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
      ← Real.rpow_mul hy.le, mul_right_comm, ← Real.rpow_add hy, hcancel, Real.rpow_zero,
      one_mul, show -(1 : ℝ) / 4 * t = -(t / 4) by ring]
  have hs : ε ^ 2 ≤ x ^ 2 + ε := by
    nlinarith only [sq_nonneg x, mul_le_mul_of_nonneg_left h1 hε.le]
  have he := (pole_product hε.le hx hs).trans (max_le le_rfl h1)
  have hd := mul_le_mul_of_nonneg_left (pole_primitive hε x).2.2 (sq_nonneg y)
  calc
    _ = X ^ t * Y ^ (1 - t) := e.symm
    _ ≤ t * X + (1 - t) * Y :=
      Real.geom_mean_le_arith_mean2_weighted ht.le (sub_nonneg.mpr ht'.le) hX hY (by ring)
    _ ≤ X + Y := add_le_add (mul_le_of_le_one_left hX ht'.le)
      (mul_le_of_le_one_left hY (sub_le_self _ ht.le))
    _ ≤ _ := by
      dsimp only [X, Y]
      linarith only [he, hd]

end MMPCheck
end
