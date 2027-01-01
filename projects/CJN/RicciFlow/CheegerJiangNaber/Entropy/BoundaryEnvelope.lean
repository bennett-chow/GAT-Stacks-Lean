/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.BoundaryIntegrand

/-! Absorb the volume scaling and Gaussian polynomial into the exact
exponential used by the localized entropy correction. -/

noncomputable section

namespace CheegerJiangNaber
open RicciFlow.Analysis

/-- The cutoff boundary envelope times curvature-scale volume has the printed
δ² exp(-1/(100δ²t)) bound, uniformly for 0 < δ²t ≤ 1. -/
theorem exists_entropyBoundaryEnvelope_bound (n : ℕ) {C Ccut V : ℝ}
    (hC : 0 ≤ C) (hCcut : 0 ≤ Ccut) (hV : 0 ≤ V) :
    ∃ Cerror : ℝ, 0 < Cerror ∧ ∀ δ t : ℝ, 0 < δ → 0 < t → δ ^ 2 * t ≤ 1 →
      entropyBoundaryEnvelope n C Ccut δ t * ((δ⁻¹) ^ n * V) ≤
        Cerror * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t)) := by
  obtain ⟨B, hB, hb⟩ := exists_inverse_rpow_affine_gaussian_absorption ((n : ℝ) / 2)
    (by norm_num : (1 / 100 : ℝ) < 1 / 24) (by positivity : 0 ≤ 4 * C + n)
    (by norm_num : (0 : ℝ) ≤ 18)
  let A := Ccut * (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp C * V
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A * B + 1, by positivity, fun δ t hδ ht hs => ?_⟩
  have he := hb (δ ^ 2 * t) (by positivity) hs
  simp only [neg_div, div_div] at he
  have hscale := curvature_heat_prefactor n hδ ht
  calc
    _ = δ ^ 2 * A * (((δ⁻¹) ^ n * t ^ (-(n : ℝ) / 2)) *
        (4 * C + n + 18 / (δ ^ 2 * t)) * Real.exp (-1 / (24 * (δ ^ 2 * t)))) := by
      unfold entropyBoundaryEnvelope
      dsimp only [A]
      ring
    _ = δ ^ 2 * A * ((((δ ^ 2 * t)⁻¹) ^ ((n : ℝ) / 2)) *
        (4 * C + n + 18 / (δ ^ 2 * t)) * Real.exp (-1 / (24 * (δ ^ 2 * t)))) := by
      rw [hscale]
    _ ≤ δ ^ 2 * A * (B * Real.exp (-1 / (100 * (δ ^ 2 * t)))) := by
      simpa only [neg_div] using
        mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg δ) hA)
    _ = (A * B) * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t)) := by
      rw [← mul_assoc (100 : ℝ) (δ ^ 2) t]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : A * B ≤ A * B + 1) (sq_nonneg δ))
      (Real.exp_pos _).le

end CheegerJiangNaber
