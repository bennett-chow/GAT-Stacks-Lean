/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Series.Gaussian
import Mathlib.Tactic

/-!
# A continuous explicit bound for the Gaussian annular series

Completing the square leaves a geometric majorant with ratio `exp (-1)`.
Its closed form supplies continuous parameter dependence in the annular
estimate, without a continuity claim about an arbitrary existential choice.
-/

noncomputable section

namespace Real

/-- Explicit Gaussian-series bound obtained from a geometric majorant. -/
theorem tsum_exp_neg_quadratic_le {k : ℝ} (hk : 0 < k) (b c : ℝ) :
    (∑' j : ℕ, exp (-k * (j : ℝ) ^ 2 + b * j + c)) ≤
      exp (c + (b + 1) ^ 2 / (4 * k)) / (1 - exp (-1)) := by
  let d := c + (b + 1) ^ 2 / (4 * k)
  have hbound (j : ℕ) : exp (-k * (j : ℝ) ^ 2 + b * j + c) ≤
      exp d * exp (-(j : ℝ)) := by
    rw [← exp_add]
    apply exp_monotone
    have he : (b + 1) ^ 2 / (4 * k) * (4 * k) = (b + 1) ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    dsimp [d]
    nlinarith only [hk, he, sq_nonneg (2 * k * (j : ℝ) - (b + 1))]
  have hs : (∑' j : ℕ, exp (-(j : ℝ))) = (1 - exp (-1))⁻¹ := by
    calc
      _ = ∑' j : ℕ, exp (-1) ^ j := by simp_rw [← exp_nat_mul, mul_neg_one]
      _ = _ := tsum_geometric_of_norm_lt_one
        (by rw [norm_of_nonneg (exp_nonneg _), exp_lt_one_iff]; norm_num)
  have h := (summable_exp_neg_quadratic hk b c).tsum_le_tsum hbound
    (summable_exp_neg_nat.mul_left (exp d))
  simpa only [tsum_mul_left, hs, d, div_eq_mul_inv] using h

/-- A closed-form positive majorant for the repaired annular estimate. -/
def gaussianAnnularConstant (l c b A : ℝ) : ℝ :=
  let q := l / (1 - l)
  exp (q * b ^ 2 - 2 * q * c ^ 2 +
    (2 * q * c * b + 4 * q * c ^ 2 + A + 1) ^ 2 / (4 * (q * c ^ 2))) /
      (1 - exp (-1))

/-- The closed-form annular constant is positive. -/
theorem gaussianAnnularConstant_pos (l c b A : ℝ) :
    0 < gaussianAnnularConstant l c b A := by
  apply div_pos (exp_pos _)
  exact sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

/-- The retained Gaussian residual is bounded by the explicit constant. -/
theorem tsum_gaussian_annular_residual_le {l c : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (hc : 0 < c) (b A : ℝ) :
    (∑' j : ℕ, exp ((l / (1 - l)) * (c * j + b) ^ 2 + A * j -
      2 * (l / (1 - l)) * (c * j - c) ^ 2)) ≤ gaussianAnnularConstant l c b A := by
  have hq : 0 < l / (1 - l) := div_pos hl0 (sub_pos.mpr hl1)
  unfold gaussianAnnularConstant
  convert tsum_exp_neg_quadratic_le (k := (l / (1 - l)) * c ^ 2) (by positivity)
    (2 * (l / (1 - l)) * c * b + 4 * (l / (1 - l)) * c ^ 2 + A)
    ((l / (1 - l)) * b ^ 2 - 2 * (l / (1 - l)) * c ^ 2) using 1
  congr 1
  funext j
  congr 1
  ring

/-- The full annular series has a continuous explicit uniform bound. -/
theorem gaussian_annular_sum_bound {l c b : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hc : 0 < c) (hb : 0 ≤ b) (A : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Summable (fun j : ℕ ↦ exp (-(max (a - c * j - b) 0) ^ 2 + A * j -
      2 * (l / (1 - l)) * (c * j - c) ^ 2)) ∧
    (∑' j : ℕ, exp (-(max (a - c * j - b) 0) ^ 2 + A * j -
      2 * (l / (1 - l)) * (c * j - c) ^ 2)) ≤
        gaussianAnnularConstant l c b A * exp (-l * a ^ 2) := by
  let q := l / (1 - l)
  let g := fun j : ℕ ↦ exp (q * (c * j + b) ^ 2 + A * j - 2 * q * (c * j - c) ^ 2)
  have hq : 0 < q := div_pos hl0 (sub_pos.mpr hl1)
  have hg : Summable g := summable_gaussian_annular_residual hq hc b A
  have hbound (j : ℕ) :
      exp (-(max (a - c * j - b) 0) ^ 2 + A * j - 2 * q * (c * j - c) ^ 2) ≤
        exp (-l * a ^ 2) * g j := by
    rw [← exp_add]
    apply exp_monotone
    have h := mul_sq_le_posPart_sub_sq_add hl0.le hl1 ha
      (b := c * j + b) (by positivity)
    dsimp [q] at *
    rw [sub_add_eq_sub_sub] at h
    linarith
  have hsum := (hg.mul_left (exp (-l * a ^ 2))).of_nonneg_of_le
    (fun j ↦ exp_nonneg _) hbound
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' j, exp (-l * a ^ 2) * g j := hsum.tsum_le_tsum hbound (hg.mul_left _)
    _ = (∑' j, g j) * exp (-l * a ^ 2) := by rw [tsum_mul_left, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (tsum_gaussian_annular_residual_le hl0 hl1 hc b A) (exp_pos _).le

/-- Joint continuity on the parameter domain used by the Gaussian argument. -/
theorem continuousOn_gaussianAnnularConstant :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ gaussianAnnularConstant
      p.1 p.2.1 p.2.2.1 p.2.2.2) {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.1} := by
  intro p hp
  rcases hp with ⟨hl0, hl1, hc⟩
  have hden : 1 - p.1 ≠ 0 := (sub_pos.mpr hl1).ne'
  have hq : 0 < p.1 / (1 - p.1) := div_pos hl0 (sub_pos.mpr hl1)
  apply ContinuousAt.continuousWithinAt
  unfold gaussianAnnularConstant
  fun_prop (disch := positivity)

end Real
