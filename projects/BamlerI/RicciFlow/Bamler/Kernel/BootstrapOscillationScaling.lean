/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.BootstrapScaling

/-!
# Normalization of the kernel oscillation term

The exact physical-scale oscillation coefficient from `NashNear` contributes
at most one quarter of the bootstrap coefficient after entropy normalization.
The proof is numerical: its only scalar input is the permitted dimensionless
deficit bound. No geometric or desired-estimate premise is added.
-/

set_option autoImplicit false
noncomputable section

open RicciFlow.Bamler.Variance

namespace RicciFlow.Bamler.HeatKernelBootstrap

private theorem radius_gradient_ratio_le {n : ℕ} {κ Δ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) :
    Real.sqrt (tailScale n * (Hn n * (timeScale n κ ^ 2 * Δ))) /
        Real.sqrt (2 * (((1 - timeScale n κ ^ 2) * Δ) - Δ / 2)) ≤
      timeScale n κ * Real.sqrt (2 * (tailScale n * Hn n)) := by
  have hη := timeScale_pos hn hκ
  have hA := tailScale_pos n
  have hH := Hn_pos n
  have hsmall := mul_le_mul_of_nonneg_right (timeScale_sq_le_quarter hn hκ) hΔ.le
  have hden : Δ / 2 ≤ 2 * (((1 - timeScale n κ ^ 2) * Δ) - Δ / 2) := by
    nlinarith only [hsmall]
  have hratio := div_le_div_of_nonneg_left
    (Real.sqrt_nonneg (tailScale n * (Hn n * (timeScale n κ ^ 2 * Δ))))
    (Real.sqrt_pos.mpr (by positivity : 0 < Δ / 2)) (Real.sqrt_le_sqrt hden)
  have hnum : 0 ≤ tailScale n * (Hn n * (timeScale n κ ^ 2 * Δ)) := by
    positivity
  have hid : tailScale n * (Hn n * (timeScale n κ ^ 2 * Δ)) / (Δ / 2) =
      timeScale n κ ^ 2 * (2 * (tailScale n * Hn n)) := by
    field_simp [hΔ.ne']
  have heq : Real.sqrt (tailScale n * (Hn n * (timeScale n κ ^ 2 * Δ))) /
      Real.sqrt (Δ / 2) =
      timeScale n κ * Real.sqrt (2 * (tailScale n * Hn n)) := by
    rw [← Real.sqrt_div hnum, hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη.le]
  exact hratio.trans_eq heq

private theorem dimensional_gradient_factor (n : ℕ) (A H : ℝ) :
    (2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (2 * (A * H)) =
      (2 : ℝ) ^ (((n : ℝ) + 1) / 2) * Real.sqrt (A * H) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- The exact near-ball oscillation term, with the midpoint bootstrap
coefficient, contributes at most `Z/4` after original-entropy normalization.
`R` and `N` may have either sign; `Z = 0` is included. -/
theorem normalized_oscillation_le
    {n : ℕ} {R κ Δ Z : ℝ} (N : ℝ)
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ)
    (hR : -R * Δ ≤ κ) (hZ : 0 ≤ Z) :
    let δ := (1 - timeScale n κ ^ 2) * Δ
    let ε := timeScale n κ ^ 2 * Δ
    let ρ := Real.sqrt (tailScale n * (Hn n * ε))
    let C := (Z / (Δ / 2) ^ ((n : ℝ) / 2)) / Real.sqrt (2 * (δ - Δ / 2)) *
      Real.exp (2 * (δ - Δ / 2) * ((n : ℝ) / (2 * (Δ / 2)) - R) +
        Real.sqrt ((n : ℝ) / (2 * δ) - R) *
          (Real.sqrt (Hn n * ε) + ρ) - N)
    Δ ^ ((n : ℝ) / 2) * Real.exp N * (2 * C * ρ) ≤ Z / 4 := by
  let η := timeScale n κ
  let ρ := Real.sqrt (tailScale n * (Hn n * (η ^ 2 * Δ)))
  let d := ((1 - η ^ 2) * Δ) - Δ / 2
  let e₁ := 2 * d * ((n : ℝ) / (2 * (Δ / 2)) - R)
  let e₂ := Real.sqrt ((n : ℝ) / (2 * ((1 - η ^ 2) * Δ)) - R) *
    (Real.sqrt (Hn n * (η ^ 2 * Δ)) + ρ)
  let C := (Z / (Δ / 2) ^ ((n : ℝ) / 2)) / Real.sqrt (2 * d) *
    Real.exp (e₁ + e₂ - N)
  have hη : 0 < η := timeScale_pos hn hκ
  have hA := tailScale_pos n
  have hH := Hn_pos n
  have hd : 0 < d := sub_pos.mpr (timeScale_gap_bounds hn hκ hΔ).2.2.1
  have hden : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by positivity)
  have hmid : 0 < (Δ / 2) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hgrad : e₁ ≤ (n : ℝ) + κ := physical_gradient_exponent_le hn hκ hΔ hR
  have hentropy : e₂ ≤ Real.log 2 := center_entropy_error_le hn hκ hΔ hR
  have hexp : Real.exp (e₁ + e₂) ≤ 2 * Real.exp ((n : ℝ) + κ) := by
    calc
      _ ≤ Real.exp (((n : ℝ) + κ) + Real.log 2) :=
        Real.exp_le_exp.mpr (add_le_add hgrad hentropy)
      _ = 2 * Real.exp ((n : ℝ) + κ) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
  have hratio : ρ / Real.sqrt (2 * d) ≤
      η * Real.sqrt (2 * (tailScale n * Hn n)) :=
    radius_gradient_ratio_le hn hκ hΔ
  have hnorm : Δ ^ ((n : ℝ) / 2) * Real.exp N * (2 * C * ρ) =
      2 * Z * (Δ ^ ((n : ℝ) / 2) / (Δ / 2) ^ ((n : ℝ) / 2)) *
        (ρ / Real.sqrt (2 * d)) * Real.exp (e₁ + e₂) := by
    dsimp only [C]
    rw [Real.exp_sub]
    field_simp [hmid.ne', hden.ne', (Real.exp_pos N).ne']
  change Δ ^ ((n : ℝ) / 2) * Real.exp N * (2 * C * ρ) ≤ Z / 4
  rw [hnorm, midpoint_rpow_ratio n hΔ]
  have hpre : 0 ≤ 2 * Z * (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  calc
    _ ≤ 2 * Z * (2 : ℝ) ^ ((n : ℝ) / 2) *
        (η * Real.sqrt (2 * (tailScale n * Hn n))) * Real.exp (e₁ + e₂) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hpre) (Real.exp_pos _).le
    _ ≤ 2 * Z * (2 : ℝ) ^ ((n : ℝ) / 2) *
        (η * Real.sqrt (2 * (tailScale n * Hn n))) * (2 * Real.exp ((n : ℝ) + κ)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 4 * ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (2 * (tailScale n * Hn n))) *
        Real.exp ((n : ℝ) + κ) * η * Z := by ring
    _ = (4 * gradientFactor n κ * η * Real.sqrt (tailScale n * Hn n)) * Z := by
      rw [dimensional_gradient_factor]
      dsimp only [gradientFactor]
      ring
    _ ≤ (1 / 4) * Z := mul_le_mul_of_nonneg_right (timeScale_oscillation_le n κ) hZ
    _ = Z / 4 := by ring

end RicciFlow.Bamler.HeatKernelBootstrap
