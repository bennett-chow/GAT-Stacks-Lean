/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Exponential

/-! # Exponential matching in potential gives rapid decay in Euclidean radius -/

open Set Filter
open scoped Topology
noncomputable section
namespace BryantBlueprint

/-- Logarithmic radius growth of order √s is sublinear in potential. -/
theorem tendsto_log_radius_div_of_sqrt {ρ : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun s => Real.log (ρ s) / Real.sqrt s) atTop (𝓝 L)) :
    Tendsto (fun s => Real.log (ρ s) / s) atTop (𝓝 0) := by
  have hh := h.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  change Real.log (ρ s) / Real.sqrt s * (Real.sqrt s)⁻¹ = Real.log (ρ s) / s
  field_simp [ne_of_gt hs, (Real.sqrt_pos.mpr hs).ne']
  rw [Real.sq_sqrt hs.le]

/-- Any fixed power of the mass radius can be absorbed into half the exponential rate. -/
theorem eventually_radius_pow_mul_exp_le {ρ : ℝ → ℝ} (hρ : ∀ᶠ s in atTop, 0 < ρ s)
    (hlog : Tendsto (fun s => Real.log (ρ s) / s) atTop (𝓝 0)) {b : ℝ} (hb : 0 < b)
    (N : ℕ) : ∀ᶠ s : ℝ in atTop, ρ s ^ N * Real.exp (-b * s) ≤ Real.exp (-(b / 2) * s) := by
  have hlim := hlog.const_mul (N : ℝ)
  rw [mul_zero] at hlim
  filter_upwards [hρ, eventually_gt_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds (half_pos hb))] with s hρs hs hsmall
  change (N : ℝ) * (Real.log (ρ s) / s) < b / 2 at hsmall
  rw [← mul_div_assoc] at hsmall
  have hN := (div_lt_iff₀ hs).mp hsmall
  rw [← Real.exp_log hρs, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- A polynomial loss in potential and any fixed Euclidean radial weight preserve
vanishing of an exponentially small error. -/
theorem ExpSmall.tendsto_weighted_radius {u ρ : ℝ → ℝ} (hu : ExpSmall u)
    (hρ : ∀ᶠ s in atTop, 0 < ρ s)
    (hlog : Tendsto (fun s => Real.log (ρ s) / s) atTop (𝓝 0)) (k N : ℕ) :
    Tendsto (fun s => ρ s ^ N * (s ^ k * u s)) atTop (𝓝 0) := by
  obtain ⟨C, hC, b, hb, herror⟩ := hu.pow_mul k
  have hnew : ExpSmall (fun s => ρ s ^ N * (s ^ k * u s)) := by
    refine ⟨C, hC, b / 2, half_pos hb, ?_⟩
    filter_upwards [hρ, herror, eventually_radius_pow_mul_exp_le hρ hlog hb N]
      with s hs he hr
    rw [abs_mul, abs_of_pos (pow_pos hs _)]
    calc
      _ ≤ ρ s ^ N * (C * Real.exp (-b * s)) := mul_le_mul_of_nonneg_left he (pow_nonneg hs.le _)
      _ = C * (ρ s ^ N * Real.exp (-b * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hC.le
  exact hnew.tendsto_zero

end BryantBlueprint
