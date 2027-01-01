/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.BootstrapScaling

/-!
# Normalization of the center-volume and tail coefficients

The full physical time gap and the original-reference entropy cancel from
the normalized numerical bounds. These are algebraic ingredients, not
heat-kernel estimates; the actual geometric estimates are proved separately.
-/

set_option autoImplicit false
noncomputable section

open RicciFlow.Bamler.Variance

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The intermediate bootstrap scale costs at most `(4/3)^(n/2)`. -/
theorem intermediate_rpow_ratio_le {n : ℕ} {κ Δ : ℝ}
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) :
    Δ ^ ((n : ℝ) / 2) /
        ((1 - timeScale n κ ^ 2) * Δ) ^ ((n : ℝ) / 2) ≤
      (4 / 3 : ℝ) ^ ((n : ℝ) / 2) := by
  have hq := timeScale_sq_le_quarter hn hκ
  have hδ : 0 < (1 - timeScale n κ ^ 2) * Δ := by
    apply mul_pos _ hΔ
    linarith only [hq]
  rw [← Real.div_rpow hΔ.le hδ.le]
  apply Real.rpow_le_rpow (div_nonneg hΔ.le hδ.le) _ (by positivity)
  apply (div_le_iff₀ hδ).mpr
  have h := mul_le_mul_of_nonneg_right hq hΔ.le
  nlinarith only [h]

/-- After normalization, the actual tail coefficient contracts by `1/8`.
The original entropy value is arbitrary and cancels exactly. -/
theorem normalized_tail_le {n : ℕ} {R κ Δ Z : ℝ} (N : ℝ)
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ)
    (hR : -R * Δ ≤ κ) (hZ : 0 ≤ Z) :
    let δ := (1 - timeScale n κ ^ 2) * Δ
    let ε := timeScale n κ ^ 2 * Δ
    Δ ^ ((n : ℝ) / 2) * Real.exp N *
        (Z / δ ^ ((n : ℝ) / 2) * Real.sqrt ((tailScale n)⁻¹) *
          Real.exp (-N + 2 * ε * ((n : ℝ) / (2 * δ) - R))) ≤ Z / 8 := by
  let δ := (1 - timeScale n κ ^ 2) * Δ
  let ε := timeScale n κ ^ 2 * Δ
  let e := 2 * ε * ((n : ℝ) / (2 * δ) - R)
  change Δ ^ ((n : ℝ) / 2) * Real.exp N *
    (Z / δ ^ ((n : ℝ) / 2) * Real.sqrt ((tailScale n)⁻¹) *
      Real.exp (-N + e)) ≤ Z / 8
  have he : Real.exp e ≤ 2 := by
    calc
      Real.exp e ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr (physical_tail_exponent_le hn hκ hΔ hR)
      _ = 2 := Real.exp_log (by norm_num)
  have hratio := intermediate_rpow_ratio_le hn hκ hΔ
  have hcancel : Real.exp N * Real.exp (-N + e) = Real.exp e := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = Z * (Δ ^ ((n : ℝ) / 2) / δ ^ ((n : ℝ) / 2)) *
        Real.sqrt ((tailScale n)⁻¹) * (Real.exp N * Real.exp (-N + e)) := by ring
    _ = Z * (Δ ^ ((n : ℝ) / 2) / δ ^ ((n : ℝ) / 2)) *
        Real.sqrt ((tailScale n)⁻¹) * Real.exp e := by rw [hcancel]
    _ ≤ Z * (4 / 3 : ℝ) ^ ((n : ℝ) / 2) *
        Real.sqrt ((tailScale n)⁻¹) * Real.exp e :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hZ)
          (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    _ ≤ Z * (4 / 3 : ℝ) ^ ((n : ℝ) / 2) *
        Real.sqrt ((tailScale n)⁻¹) * 2 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = Z * (2 * (4 / 3 : ℝ) ^ ((n : ℝ) / 2) *
        Real.sqrt ((tailScale n)⁻¹)) := by ring
    _ = Z / 8 := by rw [tail_decay]; ring

/-- The explicit original-reference center volume has a lower coefficient
depending only on dimension and scalar deficit. -/
theorem volume_coefficient_lower {n : ℕ} {R κ Δ : ℝ} (N : ℝ)
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hR : -R * Δ ≤ κ) :
    volumeFactor n κ * timeScale n κ ^ n * Δ ^ ((n : ℝ) / 2) * Real.exp N ≤
      (1 - (tailScale n)⁻¹) *
        (4 * Real.pi * Real.exp 1 * (timeScale n κ ^ 2 * Δ)) ^ ((n : ℝ) / 2) *
        Real.exp (N - Real.sqrt
          (((n : ℝ) - 2 * (timeScale n κ ^ 2 * Δ) * R) / (tailScale n - 1))) := by
  have hη := timeScale_pos hn hκ
  have hA := one_lt_tailScale n
  have hApos := tailScale_pos n
  have hgap := timeScale_gap_bounds hn hκ hΔ
  have hshort : -R * (2 * (timeScale n κ ^ 2 * Δ)) ≤ κ :=
    scalar_deficit_le_on_subinterval hκ hR (by positivity)
      (by linarith only [hgap.2.1, hΔ])
  have hrad : ((n : ℝ) - 2 * (timeScale n κ ^ 2 * Δ) * R) / (tailScale n - 1) ≤
      ((n : ℝ) + κ) / (tailScale n - 1) :=
    div_le_div_of_nonneg_right (by nlinarith only [hshort]) (sub_pos.mpr hA).le
  have he := Real.exp_le_exp.mpr
    (sub_le_sub_left (Real.sqrt_le_sqrt hrad) N)
  have hpref : 0 ≤ (1 - (tailScale n)⁻¹) *
      (4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) *
        timeScale n κ ^ n * Δ ^ ((n : ℝ) / 2) := by
    have hsub : 0 < 1 - (tailScale n)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ hA)
    positivity
  have h := mul_le_mul_of_nonneg_left he hpref
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi * Real.exp 1)
    hgap.1.le, recent_gap_rpow hη.le hΔ.le]
  unfold volumeFactor
  rw [Real.exp_sub] at h
  rw [Real.exp_neg]
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_assoc, mul_left_comm, mul_comm] using h

/-- The normalized near-ball mass-over-volume term is bounded by half of
the final candidate constant, with no remaining time or entropy parameter. -/
theorem normalized_volume_average_le {n : ℕ} {R κ Δ : ℝ} (N : ℝ)
    (hn : 0 < n) (hκ : 0 ≤ κ) (hΔ : 0 < Δ) (hR : -R * Δ ≤ κ) :
    let δ := (1 - timeScale n κ ^ 2) * Δ
    let ε := timeScale n κ ^ 2 * Δ
    let V := (1 - (tailScale n)⁻¹) *
      (4 * Real.pi * Real.exp 1 * ε) ^ ((n : ℝ) / 2) *
      Real.exp (N - Real.sqrt (((n : ℝ) - 2 * ε * R) / (tailScale n - 1)))
    Δ ^ ((n : ℝ) / 2) * Real.exp N * (Real.exp (-R * δ) / V) ≤
      kernelBound n κ / 2 := by
  let δ := (1 - timeScale n κ ^ 2) * Δ
  let ε := timeScale n κ ^ 2 * Δ
  let V := (1 - (tailScale n)⁻¹) *
    (4 * Real.pi * Real.exp 1 * ε) ^ ((n : ℝ) / 2) *
    Real.exp (N - Real.sqrt (((n : ℝ) - 2 * ε * R) / (tailScale n - 1)))
  let V₀ := volumeFactor n κ * timeScale n κ ^ n * Δ ^ ((n : ℝ) / 2) * Real.exp N
  have hη := timeScale_pos hn hκ
  have hv := volumeFactor_pos n κ
  have hd := Real.rpow_pos_of_pos hΔ ((n : ℝ) / 2)
  have hgap := timeScale_gap_bounds hn hκ hΔ
  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    exact (half_pos hΔ).le.trans hgap.2.2.1.le
  have hδΔ : δ ≤ Δ := hgap.2.2.2.le
  have hm : Real.exp (-R * δ) ≤ Real.exp κ :=
    Real.exp_le_exp.mpr (scalar_deficit_le_on_subinterval hκ hR hδ hδΔ)
  have hV₀ : 0 < V₀ := by dsimp only [V₀]; positivity
  have hV : V₀ ≤ V := volume_coefficient_lower N hn hκ hΔ hR
  have hquot := div_le_div₀ (Real.exp_pos _).le hm hV₀ hV
  change Δ ^ ((n : ℝ) / 2) * Real.exp N * (Real.exp (-R * δ) / V) ≤ _
  calc
    _ ≤ Δ ^ ((n : ℝ) / 2) * Real.exp N * (Real.exp κ / V₀) :=
      mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = kernelBound n κ / 2 := by
      dsimp only [V₀, kernelBound]
      field_simp [hd.ne', hv.ne', hη.ne', Real.exp_ne_zero]

end RicciFlow.Bamler.HeatKernelBootstrap
