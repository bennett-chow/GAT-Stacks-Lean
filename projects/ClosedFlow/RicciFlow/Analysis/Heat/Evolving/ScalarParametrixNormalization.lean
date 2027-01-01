/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalizedParametrixRemainder

/-! # Normalize an actual scalar parametrix error without ambient compactness -/
noncomputable section
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- The actual scalar remainder power becomes the integer power N+1 after
heat normalization, with exactly the original numerical coefficient. -/
theorem normalized_scalar_parametrix_bound
    (n N : ℕ) {τ x y A : ℝ} (hτ : 0 < τ)
    (hb : |x - y| ≤ A / ((N : ℝ) - (n : ℝ) / 2 + 1) *
      τ ^ ((N : ℝ) - (n : ℝ) / 2 + 1)) :
    |(4 * Real.pi * τ) ^ ((n : ℝ) / 2) * x -
      (4 * Real.pi * τ) ^ ((n : ℝ) / 2) * y| ≤
      ((4 * Real.pi) ^ ((n : ℝ) / 2) *
        (A / ((N : ℝ) - (n : ℝ) / 2 + 1))) * τ ^ (N + 1) := by
  have hc : 0 < (4 * Real.pi * τ) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have he : (4 * Real.pi * τ) ^ ((n : ℝ) / 2) *
      (A / ((N : ℝ) - (n : ℝ) / 2 + 1) * τ ^ ((N : ℝ) - (n : ℝ) / 2 + 1)) =
      ((4 * Real.pi) ^ ((n : ℝ) / 2) *
        (A / ((N : ℝ) - (n : ℝ) / 2 + 1))) * τ ^ (N + 1) := by
    rw [Real.mul_rpow (by positivity) hτ.le]
    calc
      _ = ((4 * Real.pi) ^ ((n : ℝ) / 2) *
          (A / ((N : ℝ) - (n : ℝ) / 2 + 1))) *
          (τ ^ ((n : ℝ) / 2) * τ ^ ((N : ℝ) - (n : ℝ) / 2 + 1)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hτ,
          show (n : ℝ) / 2 + ((N : ℝ) - (n : ℝ) / 2 + 1) = ((N + 1 : ℕ) : ℝ) by
            push_cast; ring,
          Real.rpow_natCast]
  rw [← mul_sub, abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left hb hc.le).trans_eq he

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
