/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.MeasureTheory.Information.GaussianTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform scale coefficients in the actual two-column Gaussian bootstrap -/
namespace RicciFlow.VolumeDichotomy

/-- At the genuine intermediate scale rho=tau/p, the actual L2 coefficient
normalizes to a constant depending on p, dimension and scalar deficit only. -/
theorem gaussian_column_l2_coefficient_scale_le
    {τ ρ p gap n κ D N : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hp : 0 < p)
    (hscale : ρ * p = τ) (hgap : gap ≤ τ) (hn : 0 ≤ n) (hκ : 0 ≤ κ) :
    τ ^ n * Real.exp (2 * N) *
        ((D / ρ ^ (n / 2)) ^ 2 *
          Real.exp (-2 * N + 4 * gap * (n / (2 * ρ) + κ / ρ))) ≤
      D ^ 2 * p ^ n * Real.exp (4 * p * (n / 2 + κ)) := by
  have hpow : (ρ ^ (n / 2)) ^ 2 = ρ ^ n := by
    rw [pow_two, ← Real.rpow_add hρ]
    congr 1
    ring
  have hratio : τ / ρ = p := (div_eq_iff hρ.ne').mpr (by linarith only [hscale])
  have hratioPow : τ ^ n / ρ ^ n = p ^ n := by
    rw [← Real.div_rpow hτ.le hρ.le, hratio]
  let F := n / (2 * ρ) + κ / ρ
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hFscale : 4 * τ * F = 4 * p * (n / 2 + κ) := by
    rw [← hscale]
    dsimp only [F]
    field_simp [hρ.ne']
  have hE : 4 * gap * F ≤ 4 * p * (n / 2 + κ) := by
    rw [← hFscale]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by norm_num)) hF
  have hcancel : Real.exp (2 * N) * Real.exp (-2 * N + 4 * gap * F) =
      Real.exp (4 * gap * F) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = D ^ 2 * (τ ^ n / ρ ^ n) *
        (Real.exp (2 * N) * Real.exp (-2 * N + 4 * gap * F)) := by
      rw [div_pow, hpow]
      dsimp only [F]
      ring
    _ = D ^ 2 * p ^ n * Real.exp (4 * gap * F) := by rw [hcancel, hratioPow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE)
      (mul_nonneg (sq_nonneg D) (Real.rpow_pos_of_pos hp n).le)

/-- The genuine H-center localization tail, with radius the physical pair
separation, is bounded by the square of the coarse target Gaussian scale. -/
theorem gaussian_center_tail_le_target_square
    {R H τ gap : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hτ : 0 < τ) (hgap : 0 < gap) (hgapτ : gap ≤ τ) :
    Real.exp (-(max (R - Real.sqrt (H * gap)) 0) ^ 2 / (4 * gap)) ≤
      Real.exp H * (Real.exp (-R ^ 2 / (64 * τ))) ^ 2 := by
  have hs := ProbabilityTheory.gaussian_shift_exp_le hR (Real.sqrt_nonneg (H * gap))
    hgap (show (0 : ℝ) < 1 by norm_num)
  rw [Real.sq_sqrt (mul_nonneg hH hgap.le)] at hs
  have hcancel : H * gap / (1 * gap) = H := by field_simp [hgap.ne']
  rw [hcancel] at hs
  have hden : -(R ^ 2) / ((4 + 1) * gap) ≤ -(R ^ 2) / (32 * τ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < (4 + 1) * gap)
      (by positivity : 0 < 32 * τ)).mpr
    have hh := mul_nonneg (sq_nonneg R) (show 0 ≤ 32 * τ - (4 + 1) * gap by linarith)
    nlinarith only [hh]
  have hexp : Real.exp (-R ^ 2 / (32 * τ)) =
      (Real.exp (-R ^ 2 / (64 * τ))) ^ 2 := by
    rw [pow_two (Real.exp (-R ^ 2 / (64 * τ))), ← Real.exp_add]
    congr 1
    field_simp [hτ.ne']
    ring
  exact hs.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hden)
    (Real.exp_pos H).le).trans_eq (by rw [hexp]))

/-- The actual original-reference Nash oscillation at the intermediate scale
has a dimensionless coefficient before the physical pair separation. -/
theorem gaussian_entropy_oscillation_scale_le
    {τ ρ p gap n κ H R : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hp : 0 < p)
    (hscale : ρ * p = τ) (hgap : gap ≤ τ) (hn : 0 ≤ n) (hκ : 0 ≤ κ)
    (hH : 0 ≤ H) :
    Real.sqrt (n / (2 * ρ) + κ / ρ) * (Real.sqrt (H * gap) + R) ≤
      Real.sqrt (p * (n / 2 + κ)) * (Real.sqrt H + R / Real.sqrt τ) := by
  have hidentity : n / (2 * ρ) + κ / ρ = p * (n / 2 + κ) / τ := by
    rw [← hscale]
    field_simp [hρ.ne', hp.ne']
  have hroot : Real.sqrt (n / (2 * ρ) + κ / ρ) =
      Real.sqrt (p * (n / 2 + κ)) / Real.sqrt τ := by
    rw [hidentity, Real.sqrt_div (by positivity : 0 ≤ p * (n / 2 + κ))]
  have hgaproot : Real.sqrt (H * gap) ≤ Real.sqrt H * Real.sqrt τ := by
    rw [← Real.sqrt_mul hH]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgap hH)
  rw [hroot]
  calc
    _ ≤ (Real.sqrt (p * (n / 2 + κ)) / Real.sqrt τ) *
        (Real.sqrt H * Real.sqrt τ + R) := mul_le_mul_of_nonneg_left
      (add_le_add hgaproot le_rfl) (by positivity)
    _ = _ := by field_simp [(Real.sqrt_pos.mpr hτ).ne']

end RicciFlow.VolumeDichotomy
