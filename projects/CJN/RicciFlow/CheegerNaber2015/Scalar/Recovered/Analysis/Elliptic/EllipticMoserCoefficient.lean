/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Cutoff
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Iteration

/-! Scalar bounds for dyadic radii and geometrically increasing elliptic powers. -/
noncomputable section
namespace DifferentialGeometry.Analysis.Parabolic.Moser

/-- The existing decreasing dyadic levels have the inverse-square gap needed
for elliptic cutoff energies when they are used as radii. -/
theorem moserUpperTimeLevel_gap_inv_sq (a b : ℝ) (k : ℕ) :
    ((moserUpperTimeLevel a b k - moserUpperTimeLevel a b (k + 1)) ^ 2)⁻¹ =
      (4 / (b - a) ^ 2) * 4 ^ k := by
  rw [← inv_pow, moserUpperTimeLevel_sub_succ_inv, div_pow]
  have hp : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * 4 ^ k := by
    calc
      ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 ^ k * 2) * (2 ^ k * 2) := by
        rw [show (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 from pow_succ _ _, pow_two]
      _ = 4 * (2 * 2) ^ k := by rw [mul_pow]; ring
      _ = (4 : ℝ) * 4 ^ k := by norm_num
  rw [hp]
  ring

/-- For n at least two, the actual cutoff and potential energy coefficient is
bounded by a fixed multiple of 16^k along the standard exponent sequence. -/
theorem elliptic_moser_energy_coefficient_le
    {n : ℕ} (hn : 2 ≤ n) {a b D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (k : ℕ) :
    D / (moserUpperTimeLevel a b k - moserUpperTimeLevel a b (k + 1)) ^ 2 +
        parabolicMoserExponent n 2 k * κ / 2 + 1 ≤
      (4 * D / (b - a) ^ 2 + κ + 1) * 16 ^ k := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hχ0 : 0 ≤ parabolicMoserGain n := by
    dsimp only [parabolicMoserGain]
    positivity
  have hχ : parabolicMoserGain n ≤ 16 := by
    have hh : (2 : ℝ) / n ≤ 1 := (div_le_one hn0).mpr hnR
    dsimp only [parabolicMoserGain]
    linarith
  have hpow := pow_le_pow_left₀ hχ0 hχ k
  have hpot : parabolicMoserExponent n 2 k * κ / 2 ≤ κ * 16 ^ k := by
    have hh := mul_le_mul_of_nonneg_right hpow hκ
    dsimp only [parabolicMoserExponent]
    nlinarith only [hh]
  have h4 : (4 : ℝ) ^ k ≤ 16 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hgap : D / (moserUpperTimeLevel a b k - moserUpperTimeLevel a b (k + 1)) ^ 2 ≤
      (4 * D / (b - a) ^ 2) * 16 ^ k := by
    rw [div_eq_mul_inv, moserUpperTimeLevel_gap_inv_sq]
    have hh := mul_le_mul_of_nonneg_left h4
      (show 0 ≤ 4 * D / (b - a) ^ 2 by positivity)
    convert hh using 1
    ring
  have h1 : (1 : ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
  nlinarith only [hgap, hpot, h1]
end DifferentialGeometry.Analysis.Parabolic.Moser
