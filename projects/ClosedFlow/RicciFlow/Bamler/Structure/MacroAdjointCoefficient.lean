/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Tactic.Linarith

/-! # Actual four-dimensional weighted-adjoint coefficient

The scalar trace is controlled by the actual Ricci square. The resulting
pointwise coefficient square is dominated by three terms of the native
improved weighted energy, on the original macroscopic time band.
-/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure

private theorem four_sum_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private theorem macro_adjoint_scalar_coefficient_sq_le
    {τ R Q A α χ χd M : ℝ} (hτ : τ ∈ Set.Icc (1 / 2 : ℝ) 4)
    (hA : 0 ≤ A) (htrace : R ^ 2 ≤ 4 * A)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hχ : χ ∈ Set.Icc (0 : ℝ) 1)
    (hder : |χd| ≤ M) :
    (χd + χ * (α * (2 / τ - R) + (α ^ 2 - α) * Q)) ^ 2 ≤
      (16 * M ^ 2 + 64) * (τ * A + τ * Q ^ 2 + 1 / τ) := by
  have hτ0 : 0 < τ := by linarith only [hτ.1]
  have hM : 0 ≤ M := (abs_nonneg _).trans hder
  have hac0 : 0 ≤ α * χ := mul_nonneg hα.1 hχ.1
  have hac1 : α * χ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hα.2 hχ.1).trans (by simpa using hχ.2)
  have hacsq : (α * χ) ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hac0 zero_le_one).mpr hac1
  have hαsq : α ^ 2 ≤ α := by
    nlinarith only [mul_nonneg hα.1 (sub_nonneg.mpr hα.2)]
  have hmabs : |α ^ 2 - α| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hαsq)]
    nlinarith only [sq_nonneg α, hα.2]
  have hcoefabs : |(α ^ 2 - α) * χ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_mul_of_nonneg_right hmabs hχ.1).trans (by simpa using hχ.2)
  have hcoefs : ((α ^ 2 - α) * χ) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hcoefabs
  have hdsq : χd ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr hder
  have htsq : ((α * χ) * (2 / τ)) ^ 2 ≤ (2 / τ) ^ 2 := by
    simpa only [mul_pow, one_mul] using
      mul_le_mul_of_nonneg_right hacsq (sq_nonneg (2 / τ))
  have hrsq : (-(α * χ) * R) ^ 2 ≤ R ^ 2 := by
    simpa only [mul_pow, neg_sq, one_mul] using
      mul_le_mul_of_nonneg_right hacsq (sq_nonneg R)
  have hqsq : (((α ^ 2 - α) * χ) * Q) ^ 2 ≤ Q ^ 2 := by
    simpa only [mul_pow, one_mul] using
      mul_le_mul_of_nonneg_right hcoefs (sq_nonneg Q)
  have hfour := four_sum_sq_le χd ((α * χ) * (2 / τ))
    (-(α * χ) * R) (((α ^ 2 - α) * χ) * Q)
  have hsplit : χd + χ * (α * (2 / τ - R) + (α ^ 2 - α) * Q) =
      χd + (α * χ) * (2 / τ) + (-(α * χ) * R) + (((α ^ 2 - α) * χ) * Q) := by ring
  have hfirst : (χd + χ * (α * (2 / τ - R) + (α ^ 2 - α) * Q)) ^ 2 ≤
      4 * (M ^ 2 + 4 / τ ^ 2 + 4 * A + Q ^ 2) := by
    rw [hsplit]
    have hid : (2 / τ) ^ 2 = 4 / τ ^ 2 := by ring
    rw [hid] at htsq
    nlinarith only [hfour, hdsq, htsq, hrsq, hqsq, htrace]
  have hMτ : 4 * M ^ 2 ≤ 16 * M ^ 2 / τ := by
    apply (le_div_iff₀ hτ0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg M)]
  have hInvτ : 16 / τ ^ 2 ≤ 32 / τ := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hτ0) hτ0).mpr
    nlinarith only [mul_nonneg hτ0.le (sub_nonneg.mpr hτ.1)]
  have hAτ : 16 * A ≤ 32 * (τ * A) := by
    nlinarith only [mul_le_mul_of_nonneg_right hτ.1 hA]
  have hQτ : 4 * Q ^ 2 ≤ 8 * (τ * Q ^ 2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hτ.1 (sq_nonneg Q)]
  have hsecond : 4 * (M ^ 2 + 4 / τ ^ 2 + 4 * A + Q ^ 2) ≤
      (16 * M ^ 2 + 32) / τ + 32 * (τ * A) + 8 * (τ * Q ^ 2) := by
    rw [add_div]
    simp only [div_eq_mul_inv] at hMτ hInvτ ⊢
    nlinarith only [hMτ, hInvτ, hAτ, hQτ]
  have hlast : (16 * M ^ 2 + 32) / τ + 32 * (τ * A) + 8 * (τ * Q ^ 2) ≤
      (16 * M ^ 2 + 64) * (τ * A + τ * Q ^ 2 + 1 / τ) := by
    have h1 := mul_nonneg (show 0 ≤ 16 * M ^ 2 + 32 by positivity)
      (mul_nonneg hτ0.le hA)
    have h2 := mul_nonneg (show 0 ≤ 16 * M ^ 2 + 56 by positivity)
      (mul_nonneg hτ0.le (sq_nonneg Q))
    have h3 : 0 ≤ 32 / τ := div_nonneg (by norm_num) hτ0.le
    simp only [div_eq_mul_inv] at h3 ⊢
    nlinarith only [h1, h2, h3]
  exact hfirst.trans (hsecond.trans hlast)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise domination of the original four-dimensional kernel-weight
adjoint coefficient by the actual Ricci and potential-gradient energy.
No curvature, coefficient or energy bound is an additional premise. -/
theorem actual_macro_adjoint_coefficient_sq_le
    (hdim : Module.finrank ℝ E = 4) (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) {τ α χ χd Cχ : ℝ}
    (hτ : τ ∈ Set.Icc (1 / 2 : ℝ) 4)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hχ : χ ∈ Set.Icc (0 : ℝ) 1)
    (hder : |χd| ≤ Cχ) :
    (χd + χ * (α * (2 / τ - metricScalarAt g x) +
      (α ^ 2 - α) * normGradSqFun g f x)) ^ 2 ≤
      (16 * Cχ ^ 2 + 64) *
        (τ * normSq0S g x 2 (metricRicciAt g x) +
          τ * normGradSqFun g f x ^ 2 + 1 / τ) := by
  apply macro_adjoint_scalar_coefficient_sq_le hτ (normSq0S_nonneg _ _ _ _)
    ?_ hα hχ hder
  simpa only [hdim, Nat.cast_ofNat] using scalar_sq_le_dim_mul_normSq_ricci g x

end RicciFlow.Bamler.Structure
