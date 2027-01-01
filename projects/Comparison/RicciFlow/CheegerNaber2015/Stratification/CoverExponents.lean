/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.ScaleWords
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absorbing scale-pattern entropy and the fixed Euclidean covering constant in the exponent. -/

noncomputable section

open Filter
open scoped NNReal

namespace Metric

/-- One refinement ratio absorbs both the per-rank packing constant and an exponential
majorant for every polynomial in the number of scales. -/
theorem exists_stratum_refinement_ratio (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ≥0, 0 < γ ∧ γ < 1 ∧ 2 * (24 : ℝ) ^ k ≤ (γ : ℝ) ^ (-η) := by
  obtain ⟨b, hb, hb'⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop hη).eventually_ge_atTop (2 * 24 ^ k))).exists
  have hb₀ := zero_lt_one.trans hb
  refine ⟨⟨b⁻¹, (inv_pos.mpr hb₀).le⟩, inv_pos.mpr hb₀, inv_lt_one_of_one_lt₀ hb, ?_⟩
  change 2 * (24 : ℝ) ^ k ≤ b⁻¹ ^ (-η)
  rw [Real.rpow_neg_eq_inv_rpow, inv_inv]
  exact hb'

/-- The complete finite-scale cardinality bound is O(r^(-k-η)) including the initial scales. -/
theorem exists_geometric_cover_cost_bound (k K : ℕ) {γ a η B C : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (hγcost : 2 * 24 ^ k ≤ γ ^ (-η)) :
    ∃ D : ℝ, 0 < D ∧ ∀ J : ℕ,
      (((K + 1) * (J + 1) ^ K : ℕ) : ℝ) * (C * (B ^ K * ((24 / γ) ^ k) ^ J)) ≤
        D * (γ ^ J * a) ^ (-(k : ℝ) - η) := by
  obtain ⟨P, hP, HP⟩ := exists_polynomial_scale_bound K (by norm_num : (1 : ℝ) < 2)
  let α := -(k : ℝ) - η
  have hstep : 2 * (24 / γ) ^ k ≤ γ ^ α := by
    have heq : γ ^ α = γ ^ (-η) / γ ^ k := by
      rw [show α = -η - (k : ℝ) by dsimp [α]; ring, Real.rpow_sub hγ, Real.rpow_natCast]
    rw [heq, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hγcost (pow_nonneg hγ.le _)
  let A := ((K : ℝ) + 1) * P * (C * B ^ K)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hap := Real.rpow_pos_of_pos ha α
  let D := A / a ^ α + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, fun J => ?_⟩
  have hJ := pow_le_pow_left₀ (by positivity) hstep J
  have h₀ : A ≤ D * a ^ α := by
    dsimp [D]; rw [add_mul, div_mul_cancel₀ _ hap.ne', one_mul]; linarith
  push_cast
  change _ ≤ D * (γ ^ J * a) ^ α
  rw [Real.mul_rpow (pow_nonneg hγ.le _) ha.le, ← Real.rpow_pow_comm hγ.le α J]
  calc
    _ ≤ (((K : ℝ) + 1) * (P * 2 ^ J)) * (C * (B ^ K * ((24 / γ) ^ k) ^ J)) := by
      gcongr
      exact HP J
    _ = A * (2 * (24 / γ) ^ k) ^ J := by dsimp [A]; rw [mul_pow]; ring
    _ ≤ (D * a ^ α) * (γ ^ α) ^ J := mul_le_mul h₀ hJ (by positivity) (by positivity)
    _ = _ := by ring

end Metric
