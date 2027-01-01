/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.BootstrapConstants

/-!
# Physical-scale algebra for the kernel bootstrap

These numerical identities and inequalities retain the actual time gap.
The scalar lower bound may have either sign. The only scalar parameter is
the nonnegative dimensionless upper bound for its deficit over the full gap.
No metric, kernel, or entropy conclusion is assumed in this module.
-/

set_option autoImplicit false
noncomputable section

open RicciFlow.Bamler.Variance

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- A scalar deficit bounded over the full time gap is bounded over every
nonnegative shorter gap, for either sign of the scalar lower bound. -/
theorem scalar_deficit_le_on_subinterval {R κ Δ δ : ℝ}
    (hκ : 0 ≤ κ) (hR : -R * Δ ≤ κ) (hδ : 0 ≤ δ) (hδΔ : δ ≤ Δ) :
    -R * δ ≤ κ := by
  by_cases h : 0 ≤ R
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hδ).trans hκ
  · exact (mul_le_mul_of_nonneg_left hδΔ (neg_nonneg.mpr (le_of_not_ge h))).trans hR

/-- The chosen recent interval is positive and at most a quarter of the
full gap. Thus the midpoint lies strictly before the intermediate slice. -/
theorem timeScale_gap_bounds {n : ℕ} {κ Δ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) :
    0 < timeScale n κ ^ 2 * Δ ∧
    timeScale n κ ^ 2 * Δ ≤ Δ / 4 ∧
    Δ / 2 < (1 - timeScale n κ ^ 2) * Δ ∧
    (1 - timeScale n κ ^ 2) * Δ < Δ := by
  have hp := mul_pos (sq_pos_of_pos (timeScale_pos hn hκ)) hΔ
  have hu := mul_le_mul_of_nonneg_right (timeScale_sq_le_quarter hn hκ) hΔ.le
  refine ⟨hp, ?_, ?_, ?_⟩ <;> nlinarith only [hp, hu, hΔ]

/-- The squared Nash-gradient coefficient has a dimensionless upper bound
when the intermediate slice is at least three quarters along the gap. -/
theorem scaled_entropy_rate_le {n : ℕ} {R κ Δ δ : ℝ}
    (hΔ : 0 < Δ) (hδ : 3 * Δ / 4 ≤ δ) (hR : -R * Δ ≤ κ) :
    ((n : ℝ) / (2 * δ) - R) * Δ ≤ entropyRate n κ := by
  have hd : 0 < 3 * Δ / 2 := by positivity
  have hd' : 3 * Δ / 2 ≤ 2 * δ := by linarith only [hδ]
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hd hd'
  have hmul := mul_le_mul_of_nonneg_right hdiv hΔ.le
  have he : ((n : ℝ) / (3 * Δ / 2)) * Δ = 2 * (n : ℝ) / 3 := by
    field_simp
  rw [he] at hmul
  unfold entropyRate
  nlinarith only [hmul, hR]

/-- The same coefficient bound in inverse-time units. -/
theorem entropy_rate_le_div {n : ℕ} {R κ Δ δ : ℝ}
    (hΔ : 0 < Δ) (hδ : 3 * Δ / 4 ≤ δ) (hR : -R * Δ ≤ κ) :
    (n : ℝ) / (2 * δ) - R ≤ entropyRate n κ / Δ :=
  (le_div_iff₀ hΔ).mpr (scaled_entropy_rate_le hΔ hδ hR)

/-- Square-root cancellation for the actual center radius and entropy
Lipschitz coefficient. The real time gap cancels exactly. -/
theorem sqrt_rate_mul_center_radius {B H A η Δ : ℝ}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hA : 0 ≤ A) (hη : 0 ≤ η) (hΔ : 0 < Δ) :
    Real.sqrt (B / Δ) *
        (Real.sqrt (H * (η ^ 2 * Δ)) + Real.sqrt (A * (H * (η ^ 2 * Δ)))) =
      η * Real.sqrt (B * H) * (1 + Real.sqrt A) := by
  rw [Real.sqrt_div hB, Real.sqrt_mul hH, Real.sqrt_mul hA,
    Real.sqrt_mul hH, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη,
    Real.sqrt_mul hB]
  have hd : Real.sqrt Δ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  field_simp [hd]

/-- The center entropy comparison costs at most a factor of two at the
chosen physical time scale; this is its exponent form. -/
theorem center_entropy_error_le {n : ℕ} {R κ Δ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hR : -R * Δ ≤ κ) :
    Real.sqrt ((n : ℝ) / (2 * ((1 - timeScale n κ ^ 2) * Δ)) - R) *
        (Real.sqrt (Hn n * (timeScale n κ ^ 2 * Δ)) +
          Real.sqrt (tailScale n * (Hn n * (timeScale n κ ^ 2 * Δ)))) ≤
      Real.log 2 := by
  have hη := timeScale_pos hn hκ
  have hB := entropyRate_pos hn hκ
  have hquarter := mul_le_mul_of_nonneg_right (timeScale_sq_le_quarter hn hκ) hΔ.le
  have hδ : 3 * Δ / 4 ≤ (1 - timeScale n κ ^ 2) * Δ := by
    nlinarith only [hquarter]
  have hrate := Real.sqrt_le_sqrt (entropy_rate_le_div (n := n) hΔ hδ hR)
  have hprod := mul_le_mul_of_nonneg_right hrate
    (add_nonneg (Real.sqrt_nonneg (Hn n * (timeScale n κ ^ 2 * Δ)))
      (Real.sqrt_nonneg (tailScale n * (Hn n * (timeScale n κ ^ 2 * Δ)))))
  rw [sqrt_rate_mul_center_radius hB.le (Hn_pos n).le (tailScale_pos n).le hη.le hΔ]
    at hprod
  exact hprod.trans (timeScale_entropy_error_le hn hκ)

/-- The entropy-moment tail exponent is at most `log 2` on the chosen recent
interval. No sign premise on the left entropy-rate expression is needed. -/
theorem physical_tail_exponent_le {n : ℕ} {R κ Δ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hR : -R * Δ ≤ κ) :
    2 * (timeScale n κ ^ 2 * Δ) *
        ((n : ℝ) / (2 * ((1 - timeScale n κ ^ 2) * Δ)) - R) ≤
      Real.log 2 := by
  have hquarter := mul_le_mul_of_nonneg_right (timeScale_sq_le_quarter hn hκ) hΔ.le
  have hδ : 3 * Δ / 4 ≤ (1 - timeScale n κ ^ 2) * Δ := by
    nlinarith only [hquarter]
  have h := mul_le_mul_of_nonneg_left (scaled_entropy_rate_le (n := n) hΔ hδ hR)
    (by positivity : 0 ≤ 2 * timeScale n κ ^ 2)
  have he : 2 * (timeScale n κ ^ 2 * Δ) *
        ((n : ℝ) / (2 * ((1 - timeScale n κ ^ 2) * Δ)) - R) ≤
      2 * timeScale n κ ^ 2 * entropyRate n κ := by
    nlinarith only [h]
  exact he.trans (timeScale_tail_exponent_le hn hκ)

/-- The midpoint-to-intermediate gradient exponent uses only the
dimensionless scalar deficit, including positive scalar lower bounds. -/
theorem physical_gradient_exponent_le {n : ℕ} {R κ Δ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hR : -R * Δ ≤ κ) :
    2 * (((1 - timeScale n κ ^ 2) * Δ) - Δ / 2) *
        ((n : ℝ) / (2 * (Δ / 2)) - R) ≤
      (n : ℝ) + κ := by
  have hq := timeScale_sq_le_quarter hn hκ
  have hsq := sq_nonneg (timeScale n κ)
  have hβ : 0 ≤ 1 - 2 * timeScale n κ ^ 2 := by linarith only [hq]
  have hβ1 : 1 - 2 * timeScale n κ ^ 2 ≤ 1 := by linarith only [hsq]
  have hnr : (n : ℝ) - R * Δ ≤ (n : ℝ) + κ := by linarith only [hR]
  have h := (mul_le_mul_of_nonneg_left hnr hβ).trans
    (mul_le_mul_of_nonneg_right hβ1 (add_nonneg (Nat.cast_nonneg n) hκ))
  have he : 2 * (((1 - timeScale n κ ^ 2) * Δ) - Δ / 2) *
        ((n : ℝ) / (2 * (Δ / 2)) - R) =
      (1 - 2 * timeScale n κ ^ 2) * ((n : ℝ) - R * Δ) := by
    field_simp
    ring
  simpa only [he, one_mul] using h

/-- The fractional power of the recent gap has the natural dimensional
factor `η^n`, with no choice of a square root or sign ambiguity. -/
theorem recent_gap_rpow {n : ℕ} {η Δ : ℝ} (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) :
    (η ^ 2 * Δ) ^ ((n : ℝ) / 2) = η ^ n * Δ ^ ((n : ℝ) / 2) := by
  rw [Real.mul_rpow (sq_nonneg η) hΔ]
  have he : (η ^ 2) ^ ((n : ℝ) / 2) = η ^ n := by
    rw [← Real.rpow_two, ← Real.rpow_mul hη]
    rw [show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
  rw [he]

/-- Normalizing the midpoint bootstrap loses precisely the dimensional
factor `2^(n/2)`. -/
theorem midpoint_rpow_ratio (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ ^ ((n : ℝ) / 2) / (Δ / 2) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [← Real.div_rpow hΔ.le (by positivity)]
  congr 1
  field_simp

end RicciFlow.Bamler.HeatKernelBootstrap
