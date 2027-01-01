/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summability with a retained Gaussian decay factor

These estimates support the annular argument in Bamler III,
arXiv:2009.03243v2, `Prop_inheriting_bounds`. A uniform bound for each
annulus cannot be summed without retaining decay in the annulus index.
-/

namespace Real

/-- An exponential of a strictly negative quadratic is summable on the natural numbers,
with arbitrary linear and constant terms. -/
theorem summable_exp_neg_quadratic {k : ℝ} (hk : 0 < k) (b c : ℝ) :
    Summable (fun n : ℕ ↦ exp (-k * (n : ℝ) ^ 2 + b * n + c)) := by
  let d := c + (b + 1) ^ 2 / (4 * k)
  have hbound (n : ℕ) : -k * (n : ℝ) ^ 2 + b * n + c ≤ d - n := by
    have hden : 0 < 4 * k := by positivity
    have heq : (b + 1) ^ 2 / (4 * k) * (4 * k) = (b + 1) ^ 2 :=
      div_mul_cancel₀ _ (ne_of_gt hden)
    dsimp [d]
    nlinarith [sq_nonneg (2 * k * (n : ℝ) - (b + 1))]
  refine (summable_exp_neg_nat.mul_left (exp d)).of_nonneg_of_le
    (fun _ ↦ exp_nonneg _) fun n ↦ ?_
  calc
    exp (-k * (n : ℝ) ^ 2 + b * n + c) ≤ exp (d - n) := exp_monotone (hbound n)
    _ = exp d * exp (-(n : ℝ)) := by rw [sub_eq_add_neg, exp_add]

/-- The weighted square inequality used to separate the value being estimated
from the annulus radius. -/
theorem mul_sq_add_le_sq_add_div_mul_sq {l : ℝ} (hl : l < 1) (x y : ℝ) :
    l * (x + y) ^ 2 ≤ x ^ 2 + l / (1 - l) * y ^ 2 := by
  have hden : 0 < 1 - l := sub_pos.mpr hl
  have hid : x ^ 2 + l / (1 - l) * y ^ 2 =
      ((1 - l) * x ^ 2 + l * y ^ 2) / (1 - l) := by
    field_simp
  rw [hid, le_div_iff₀ hden]
  nlinarith [sq_nonneg ((1 - l) * x - l * y)]

/-- Positive-part form of the weighted square inequality. -/
theorem mul_sq_le_posPart_sub_sq_add {l a b : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    l * a ^ 2 ≤ (max (a - b) 0) ^ 2 + l / (1 - l) * b ^ 2 := by
  have hmax : a ≤ max (a - b) 0 + b := by linarith [le_max_left (a - b) 0]
  have hsq : a ^ 2 ≤ (max (a - b) 0 + b) ^ 2 :=
    sq_le_sq₀ ha (add_nonneg (le_max_right _ _) hb) |>.mpr hmax
  exact (mul_le_mul_of_nonneg_left hsq hl₀).trans
    (mul_sq_add_le_sq_add_div_mul_sq hl₁ _ _)

/-- The residual annular factor is summable; its leading coefficient is strictly
negative. This is the decay that must not be discarded in the annular argument. -/
theorem summable_gaussian_annular_residual {q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (b A : ℝ) :
    Summable (fun j : ℕ ↦
      exp (q * (c * j + b) ^ 2 + A * j - 2 * q * (c * j - c) ^ 2)) := by
  convert summable_exp_neg_quadratic (k := q * c ^ 2) (by positivity)
    (2 * q * c * b + 4 * q * c ^ 2 + A) (q * b ^ 2 - 2 * q * c ^ 2) using 1
  funext j
  congr 1
  ring

/-- Uniform annular Gaussian estimate. The constant depends only on `l`, `c`, `b`,
and `A`, and is chosen before the arbitrary nonnegative value `a`.

This repairs the last series estimate in the proof of Bamler III,
`Prop_inheriting_bounds`, without changing the proposition's conclusion. -/
theorem exists_gaussian_annular_sum_bound {l c b : ℝ} (hl₀ : 0 < l) (hl₁ : l < 1)
    (hc : 0 < c) (hb : 0 ≤ b) (A : ℝ) :
    ∃ C > 0, ∀ a : ℝ, 0 ≤ a →
      Summable (fun j : ℕ ↦ exp (-(max (a - c * j - b) 0) ^ 2 + A * j -
        2 * (l / (1 - l)) * (c * j - c) ^ 2)) ∧
      (∑' j : ℕ, exp (-(max (a - c * j - b) 0) ^ 2 + A * j -
        2 * (l / (1 - l)) * (c * j - c) ^ 2)) ≤ C * exp (-l * a ^ 2) := by
  let q := l / (1 - l)
  let g := fun j : ℕ ↦ exp (q * (c * j + b) ^ 2 + A * j - 2 * q * (c * j - c) ^ 2)
  have hq : 0 < q := div_pos hl₀ (sub_pos.mpr hl₁)
  have hg : Summable g := summable_gaussian_annular_residual hq hc b A
  refine ⟨∑' j, g j, ?_, ?_⟩
  · exact lt_of_lt_of_le (exp_pos _) (hg.le_tsum 0 (fun j _ ↦ exp_nonneg _))
  intro a ha
  have hbound (j : ℕ) :
      exp (-(max (a - c * j - b) 0) ^ 2 + A * j - 2 * q * (c * j - c) ^ 2) ≤
        exp (-l * a ^ 2) * g j := by
    rw [← exp_add]
    apply exp_monotone
    have h := mul_sq_le_posPart_sub_sq_add hl₀.le hl₁ ha
      (b := c * j + b) (by positivity)
    dsimp [q] at *
    rw [sub_add_eq_sub_sub] at h
    linarith
  have hsum := (hg.mul_left (exp (-l * a ^ 2))).of_nonneg_of_le
    (fun j ↦ exp_nonneg _) hbound
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' j, exp (-l * a ^ 2) * g j :=
      hsum.tsum_le_tsum hbound (hg.mul_left _)
    _ = (∑' j, g j) * exp (-l * a ^ 2) := by rw [tsum_mul_left, mul_comm]

end Real
