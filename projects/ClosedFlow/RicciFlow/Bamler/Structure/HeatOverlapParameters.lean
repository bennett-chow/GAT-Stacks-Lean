/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelProfile
import RicciFlow.Bamler.Structure.SelfsimilarHeatPropagation

/-! # Positive parameter choices for preserving heat overlap -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology NNReal

namespace RicciFlow.Bamler.Structure

/-- One power exponent for the given normalized kernel profile and
terminal-gap budget. The exponent is fixed before the flow and radius. -/
def kernelPowerSmallExponent (n : ℕ) (R : ℝ) (L : ℝ≥0) : ℝ :=
  (2 + 32 * (kernelProfileLipschitz n 1 R : ℝ) ^ 2 * L)⁻¹

theorem kernelPowerSmallExponent_mem (n : ℕ) (R : ℝ) (L : ℝ≥0) :
    kernelPowerSmallExponent n R L ∈ Ioo (0 : ℝ) 1 := by
  have hz : 0 ≤ 32 * (kernelProfileLipschitz n 1 R : ℝ) ^ 2 * L := by positivity
  have hd : 0 < 2 + 32 * (kernelProfileLipschitz n 1 R : ℝ) ^ 2 * L := by positivity
  unfold kernelPowerSmallExponent
  refine ⟨inv_pos.mpr hd, ?_⟩
  exact (inv_lt_one₀ hd).mpr (by linarith only [hz])

/-- The chosen exponent meets the exact power-comparison smallness
condition, including a zero terminal-gap budget. -/
theorem kernelPowerSmallExponent_small (n : ℕ) (R : ℝ) (L : ℝ≥0) :
    let l := kernelPowerSmallExponent n R L
    32 * (l / (1 - l)) * (kernelProfileLipschitz n 1 R : ℝ) ^ 2 * L ≤ 1 := by
  let z := 32 * (kernelProfileLipschitz n 1 R : ℝ) ^ 2 * L
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have h₁ : 0 < 1 + z := by positivity
  have h₂ : 0 < 2 + z := by positivity
  have hf : (2 + z)⁻¹ / (1 - (2 + z)⁻¹) = 1 / (1 + z) := by
    field_simp [h₁.ne', h₂.ne']
    linear_combination mul_inv_cancel₀ h₁.ne'
  change 32 * ((2 + z)⁻¹ / (1 - (2 + z)⁻¹)) *
    (kernelProfileLipschitz n 1 R : ℝ) ^ 2 * L ≤ 1
  rw [hf]
  calc
    _ = z / (1 + z) := by dsimp only [z]; ring
    _ ≤ 1 := (div_le_one h₁).mpr (by linarith)

/-- A positive threshold makes the loss smaller than half the initial
overlap coefficient. It is selected before all geometric data and also
fits the required enlarged selfsimilarity band. -/
theorem exists_selfsimilarHeatOverlapError_threshold
    (n : ℕ) (Y ε η A L C V c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∃ δ₀ > 0, δ₀ ≤ ε / 2 ∧ ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      C * V * selfsimilarHeatOverlapError n Y ε η A L δ ≤ c / 2 := by
  have hh : Tendsto (fun δ => C * V * selfsimilarHeatOverlapError n Y ε η A L δ)
      (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_selfsimilarHeatOverlapError_zero n Y ε η A L).const_mul (C * V)
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ),
      C * V * selfsimilarHeatOverlapError n Y ε η A L δ < c / 2 :=
    hh.eventually (gt_mem_nhds (half_pos hc))
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min (ε / 2) (ρ / 2), lt_min (half_pos hε) (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

end RicciFlow.Bamler.Structure
