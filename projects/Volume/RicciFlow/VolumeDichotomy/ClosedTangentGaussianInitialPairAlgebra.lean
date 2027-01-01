/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The finite initial pair Gaussian from a physical reference Gaussian -/
namespace RicciFlow.VolumeDichotomy

/-- Two single-pole reference-metric Gaussians give a pair Gaussian in any
metric satisfying the displayed genuine distance comparison. No center drift
or injectivity estimate is needed. -/
theorem pair_gaussian_of_two_reference_gaussians
    {a₁ a₂ A B c d u v : ℝ}
    (ha₂ : 0 ≤ a₂) (hA : 0 ≤ A) (hB : 0 < B) (hc : 0 < c)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (htriangle : Real.sqrt c * d ≤ u + v)
    (h₁ : a₁ ≤ A * Real.exp (-u ^ 2 / B))
    (h₂ : a₂ ≤ A * Real.exp (-v ^ 2 / B)) :
    a₁ * a₂ ≤ A ^ 2 * Real.exp (-c * d ^ 2 / (2 * B)) := by
  have hquad : c * d ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
    have hh := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) hd)
      (add_nonneg hu hv)).mpr htriangle
    rw [mul_pow, Real.sq_sqrt hc.le] at hh
    nlinarith only [hh, sq_nonneg (u - v)]
  have hidentity : (-u ^ 2 / B + -v ^ 2 / B) * (2 * B) = -2 * (u ^ 2 + v ^ 2) := by
    field_simp [hB.ne']
    ring
  have hexponent : -u ^ 2 / B + -v ^ 2 / B ≤ -c * d ^ 2 / (2 * B) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * B)).mpr
    rw [hidentity]
    linarith
  calc
    a₁ * a₂ ≤ (A * Real.exp (-u ^ 2 / B)) * (A * Real.exp (-v ^ 2 / B)) :=
      mul_le_mul h₁ h₂ ha₂ (mul_nonneg hA (Real.exp_pos _).le)
    _ = A ^ 2 * Real.exp (-u ^ 2 / B + -v ^ 2 / B) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (sq_nonneg A)

end RicciFlow.VolumeDichotomy
