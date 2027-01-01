/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.BootstrapScaling

/-!
# Gaussian bootstrap coefficients at the actual time scale

The actual time gap cancels from the kernel coefficient and the near/far
exponents. These numerical inequalities apply directly to the same actual
kernel; no rescaled metric or newly constructed kernel is needed.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The normalized earlier-slice kernel coefficient is controlled by the
full-gap scalar deficit and the chosen time fraction. -/
theorem gaussian_physical_kernel_coefficient_le {n : ℕ} {R κ Δ θ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : -R * Δ ≤ κ) :
    Δ ^ ((n : ℝ) / 2) *
        (kernelBound n (max 0 (-R * (θ * Δ))) / (θ * Δ) ^ ((n : ℝ) / 2)) ≤
      kernelBound n κ / θ ^ ((n : ℝ) / 2) := by
  have hshort := scalar_deficit_le_on_subinterval hκ hR (mul_pos hθ hΔ).le
    (by nlinarith only [mul_le_mul_of_nonneg_right hθ1 hΔ.le])
  have hm := kernelBound_monotoneOn hn
    (show max 0 (-R * (θ * Δ)) ∈ Set.Ici 0 from
      le_max_left (0 : ℝ) (-R * (θ * Δ)))
    (show κ ∈ Set.Ici 0 from hκ) (max_le hκ hshort)
  have hpΔ := Real.rpow_pos_of_pos hΔ ((n : ℝ) / 2)
  have hpθ := Real.rpow_pos_of_pos hθ ((n : ℝ) / 2)
  rw [Real.mul_rpow hθ.le hΔ.le]
  calc
    _ = kernelBound n (max 0 (-R * (θ * Δ))) / θ ^ ((n : ℝ) / 2) := by
      field_simp [hpΔ.ne', hpθ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hm hpθ.le

/-- The actual entropy-rate coefficient has a uniform dimensionless bound
at every positive time fraction at most one. No sign assumption on `R`. -/
theorem gaussian_scaled_entropy_rate_le (n : ℕ) {R κ Δ θ : ℝ}
    (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hR : -R * Δ ≤ κ) :
    ((n : ℝ) / (2 * (θ * Δ)) - R) * Δ ≤ ((n : ℝ) / 2 + κ) / θ := by
  apply (le_div_iff₀ hθ).mpr
  have hRθ := mul_le_mul_of_nonneg_right hR hθ.le
  have hκθ := mul_le_mul_of_nonneg_left hθ1 hκ
  have he : (((n : ℝ) / (2 * (θ * Δ)) - R) * Δ) * θ =
      (n : ℝ) / 2 + (-R * Δ) * θ := by
    field_simp
    ring
  rw [he]
  nlinarith only [hRθ, hκθ]

private theorem recent_sqrt_le {H Δ θ : ℝ}
    (hH : 0 ≤ H) (hΔ : 0 ≤ Δ) (hθ : 0 ≤ θ) :
    Real.sqrt (H * ((1 - θ) * Δ)) ≤ Real.sqrt Δ * Real.sqrt H := by
  have hp := mul_nonneg (mul_nonneg hH hθ) hΔ
  calc
    _ ≤ Real.sqrt (H * Δ) := Real.sqrt_le_sqrt (by nlinarith only [hp])
    _ = _ := by rw [Real.sqrt_mul hH]; ring

/-- The near-ball entropy exponent loses no physical time scale. This
also includes time fraction one, where the remaining center budget is zero. -/
theorem gaussian_physical_near_exponent_le (n : ℕ) {R κ Δ θ H d : ℝ}
    (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hR : -R * Δ ≤ κ) (hH : 0 ≤ H) (hd : 0 ≤ d) :
    Real.sqrt ((n : ℝ) / (2 * (θ * Δ)) - R) *
        (Real.sqrt (H * ((1 - θ) * Δ)) + 10 * Real.sqrt Δ * d) ≤
      Real.sqrt (((n : ℝ) / 2 + κ) / θ) * (Real.sqrt H + 10 * d) := by
  let A := (n : ℝ) / (2 * (θ * Δ)) - R
  have hrate := gaussian_scaled_entropy_rate_le n hκ hΔ hθ hθ1 hR
  have hradius : Real.sqrt (H * ((1 - θ) * Δ)) + 10 * Real.sqrt Δ * d ≤
      Real.sqrt Δ * (Real.sqrt H + 10 * d) := by
    nlinarith only [recent_sqrt_le hH hΔ.le hθ.le]
  have hsA : Real.sqrt A * Real.sqrt Δ ≤ Real.sqrt (((n : ℝ) / 2 + κ) / θ) := by
    calc
      _ = Real.sqrt (A * Δ) := by
        rw [mul_comm A Δ, Real.sqrt_mul hΔ.le]
        ring
      _ ≤ _ := Real.sqrt_le_sqrt hrate
  calc
    _ ≤ Real.sqrt A * (Real.sqrt Δ * (Real.sqrt H + 10 * d)) :=
      mul_le_mul_of_nonneg_left hradius (Real.sqrt_nonneg A)
    _ = (Real.sqrt A * Real.sqrt Δ) * (Real.sqrt H + 10 * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsA (by positivity)

/-- Outside the dimensionless center radius, the physical far exponent
has the exact quadratic decay needed by the Gaussian bootstrap algebra. -/
theorem gaussian_physical_far_exponent_le (n : ℕ) {R κ Δ θ H d : ℝ}
    (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : -R * Δ ≤ κ) (hH : 0 ≤ H) (hd : Real.sqrt H ≤ d) :
    2 * ((1 - θ) * Δ) * ((n : ℝ) / (2 * (θ * Δ)) - R) -
        (max (10 * Real.sqrt Δ * d - Real.sqrt (H * ((1 - θ) * Δ))) 0) ^ 2 /
          (8 * ((1 - θ) * Δ)) ≤
      2 * ((n : ℝ) / 2 + κ) / θ - 81 * d ^ 2 / 8 := by
  let a := (n : ℝ) / 2 + κ
  let A := (n : ℝ) / (2 * (θ * Δ)) - R
  let h := Real.sqrt (H * ((1 - θ) * Δ))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hd0 : 0 ≤ d := (Real.sqrt_nonneg H).trans hd
  have hgap : 0 < 1 - θ := sub_pos.mpr hθ1
  have hrate : A * Δ ≤ a / θ :=
    gaussian_scaled_entropy_rate_le n hκ hΔ hθ hθ1.le hR
  have hmoment : 2 * ((1 - θ) * Δ) * A ≤ 2 * a / θ := by
    have hm₁ := mul_le_mul_of_nonneg_left hrate
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hgap.le)
    have hm₂ := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hθ.le)
      (show 0 ≤ 2 * (a / θ) by positivity)
    calc
      _ = 2 * (1 - θ) * (A * Δ) := by ring
      _ ≤ 2 * (1 - θ) * (a / θ) := hm₁
      _ = (1 - θ) * (2 * (a / θ)) := by ring
      _ ≤ 1 * (2 * (a / θ)) := hm₂
      _ = _ := by ring
  have hradius : 9 * Real.sqrt Δ * d ≤ 10 * Real.sqrt Δ * d - h := by
    have hh : h ≤ Real.sqrt Δ * Real.sqrt H := recent_sqrt_le hH hΔ.le hθ.le
    have hm := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg Δ)
    nlinarith only [hh, hm]
  have hlow : 9 * Real.sqrt Δ * d ≤ max (10 * Real.sqrt Δ * d - h) 0 :=
    hradius.trans (le_max_left _ _)
  have hsq := pow_le_pow_left₀ (show 0 ≤ 9 * Real.sqrt Δ * d by positivity) hlow 2
  have he : (9 * Real.sqrt Δ * d) ^ 2 = 81 * d ^ 2 * Δ := by
    simp only [mul_pow, Real.sq_sqrt hΔ.le]
    ring
  rw [he] at hsq
  have htail : 81 * d ^ 2 / 8 ≤
      (max (10 * Real.sqrt Δ * d - h) 0) ^ 2 / (8 * ((1 - θ) * Δ)) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (mul_pos hgap hΔ))).mpr
    calc
      _ = 81 * d ^ 2 * ((1 - θ) * Δ) := by ring
      _ ≤ 81 * d ^ 2 * Δ := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hθ.le hΔ.le]) (by positivity)
      _ ≤ _ := hsq
  exact sub_le_sub hmoment htail

end RicciFlow.Bamler.HeatKernelBootstrap
