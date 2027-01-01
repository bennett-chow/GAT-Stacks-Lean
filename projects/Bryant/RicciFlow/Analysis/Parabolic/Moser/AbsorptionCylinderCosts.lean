/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.DyadicCylinderCosts
import RicciFlow.Analysis.Parabolic.Moser.ExactIterationCost

/-! # Costs for expanding cylinders in L2-to-L1 absorption -/
noncomputable section
open DifferentialGeometry.Analysis.Parabolic.Moser
open DifferentialGeometry.Analysis.Parabolic.Energy
namespace RicciFlow.Analysis.Parabolic

/-- A midpoint inner radius contains the previous closed ball and leaves
half the dyadic gap to the next ball. Its inverse squared gap retains the
original radius difference with an explicit geometric cost. -/
theorem expanding_midpoint_radius_cost {r R : ℝ} (k : ℕ) :
    (moserTimeLevel r R (k + 1) -
      (moserTimeLevel r R k + moserTimeLevel r R (k + 1)) / 2)⁻¹ ^ 2 ≤
    (16 / (R - r) ^ 2) * 16 ^ k := by
  have he : moserTimeLevel r R (k + 1) -
      (moserTimeLevel r R k + moserTimeLevel r R (k + 1)) / 2 =
    (moserUpperTimeLevel r R k - moserUpperTimeLevel r R (k + 1)) / 2 := by
    dsimp only [moserTimeLevel, moserUpperTimeLevel]
    ring
  rw [he, inv_div, div_pow]
  have h := mul_le_mul_of_nonneg_left (dyadic_radius_gap_cost (r := r) (R := R) k)
    (by norm_num : (0 : ℝ) ≤ 4)
  simp only [inv_pow] at h
  convert h using 1 <;> ring

/-- The combined actual cutoff cost between consecutive expanding cylinders
has one explicit geometric bound. The midpoint radius permits estimates on
the entire previous closed ball. -/
theorem expanding_cylinder_cutoff_cost {a c r R C : ℝ}
    (hac : a < c) (hC : 0 ≤ C) (k : ℕ) :
    2 * (4 * C * (moserTimeLevel r R (k + 1) -
        (moserTimeLevel r R k + moserTimeLevel r R (k + 1)) / 2)⁻¹ ^ 2 +
      2 * timeCutoffDerivConstant / (moserUpperTimeLevel a c k - moserUpperTimeLevel a c (k + 1))) ≤
    (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) * 16 ^ k := by
  have hs := mul_le_mul_of_nonneg_left (expanding_midpoint_radius_cost (r := r) (R := R) k)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC)
  have ht := mul_le_mul_of_nonneg_left (moserUpperTimeLevel_sub_succ_inv_le_mul_pow hac k)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) timeCutoffDerivConstant_nonneg)
  rw [← div_eq_mul_inv] at ht
  calc
    _ ≤ 2 * ((4 * C) * ((16 / (R - r) ^ 2) * 16 ^ k) +
      (2 * timeCutoffDerivConstant) * ((2 / (c - a)) * 16 ^ k)) := by linarith
    _ = _ := by ring

/-- A uniform normalized Sobolev coefficient and a geometrically growing
energy coefficient give the exact geometric L2 cost required by absorption. -/
theorem l2_moser_cost_geometric_bound (n : ℕ) [NeZero n]
    {B A B₀ A₀ : ℝ} (hB : 0 < B) (hA : 0 < A) (hB₀ : 0 ≤ B₀) (hA₀ : 0 ≤ A₀)
    (k : ℕ) (hBB : B ≤ B₀) (hAA : A ≤ A₀ * 16 ^ k) :
    Real.exp (∑' j, moserIterationCost (parabolicMoserDecay n)
      ((parabolicMoserDecay n * Real.log B + Real.log A) / 2)
      (Real.log 16 / 2) j) ≤
    (B₀ ^ ((n : ℝ) / 4) * A₀ ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)) *
      ((16 : ℝ) ^ (((n : ℝ) + 2) / 4)) ^ k := by
  rw [l2_moser_cost_factor n hB hA]
  calc
    _ ≤ B₀ ^ ((n : ℝ) / 4) * (A₀ * 16 ^ k) ^ (((n : ℝ) + 2) / 4) *
        (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
      exact mul_le_mul (Real.rpow_le_rpow hB.le hBB (by positivity))
        (Real.rpow_le_rpow hA.le hAA (by positivity)) (Real.rpow_nonneg hA.le _)
        (Real.rpow_nonneg hB₀ _)
    _ = _ := by
      rw [Real.mul_rpow hA₀ (pow_nonneg (by norm_num) k),
        ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 16)]
      ring

end RicciFlow.Analysis.Parabolic
