/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.LogSobolevScaled
import RicciFlow.Analysis.Euclidean.GaussianWeightedIntegrals

/-! # Sharp Euclidean logarithmic Sobolev for compact C2 tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory InnerProductSpace
namespace RicciFlow.Analysis.Euclidean

/-- Exact exponential-potential expression for the variance-2τ Gaussian
density, with its dimension constant retained. -/
theorem gaussian_density_eq_exp {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * τ)) =
      Real.exp (-2 * ((n : ℝ) / 4 * Real.log (4 * Real.pi * τ) +
        (1 / (8 * τ)) * ‖x‖ ^ 2)) := by
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The sharp Euclidean logarithmic Sobolev inequality for a real C2 compactly
supported test, with its actual mass term. No sign or normalization is assumed. -/
theorem sharp_logSobolev_of_contDiff_two {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    4 * τ * (∫ x, ‖gradient f x‖ ^ 2) - (∫ x, f x ^ 2 * Real.log (f x ^ 2)) +
      (∫ x, f x ^ 2) * Real.log (∫ x, f x ^ 2) ≥
        ((n : ℝ) + (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) * (∫ x, f x ^ 2) := by
  let a := (n : ℝ) / 4 * Real.log (4 * Real.pi * τ)
  let b := 1 / (8 * τ)
  let w (x : EuclideanSpace ℝ (Fin n)) := f x * Real.exp (a + b * ‖x‖ ^ 2)
  have hw : ContDiff ℝ 2 w :=
    hf.mul (contDiff_const.add
      (contDiff_const.mul (contDiff_norm_sq ℝ :
        ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2)))).exp
  have hwc : HasCompactSupport w := hc.mul_right
  have hg := RicciFlow.Analysis.Gaussian.gaussianEntropy_sq_le_two_tau hτ hw hwc
  dsimp only at hg
  simp_rw [gaussian_density_eq_exp hτ] at hg
  change (∫ x, w x ^ 2 * Real.log (w x ^ 2) ∂volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2))))) -
    (∫ x, w x ^ 2 ∂volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2))))) *
    Real.log (∫ x, w x ^ 2 ∂volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2))))) ≤
    4 * τ * ∫ x, ‖gradient w x‖ ^ 2 ∂volume.withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2 * (a + b * ‖x‖ ^ 2)))) at hg
  dsimp only [w] at hg
  rw [integral_exp_conjugate_sq_log hf.continuous hc,
    integral_exp_conjugate_sq, integral_exp_conjugate_gradient_sq
      (hf.of_le (by norm_num)) hc] at hg
  have hb1 : 4 * τ * (2 * b) = 1 := by dsimp [b]; field_simp [hτ.ne']; ring
  have hb2 : 4 * τ * (4 * b ^ 2) = 2 * b := by dsimp [b]; field_simp [hτ.ne']; ring
  have hr (energy mass moment : ℝ) :
      4 * τ * (energy - 2 * b * (n : ℝ) * mass + 4 * b ^ 2 * moment) =
        4 * τ * energy - (n : ℝ) * mass + 2 * b * moment := by
    calc
      _ = 4 * τ * energy - (4 * τ * (2 * b)) * (n : ℝ) * mass +
          (4 * τ * (4 * b ^ 2)) * moment := by ring
      _ = _ := by rw [hb1, hb2]; ring
  rw [hr] at hg
  dsimp only [a] at hg
  nlinarith only [hg]

end RicciFlow.Analysis.Euclidean
