/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceHessianThreshold

/-! # Uniform numerical parameters for the original small test budget -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- A common sufficiently small residual and Hessian budget makes the
combined test budget small. This choice is purely numerical. -/
theorem exists_potentialDifferenceSmallBudget_error_tolerance
    (n : ℕ) (θ L : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ρ > 0, (Real.sqrt θ)⁻¹ *
      (ρ + Real.sqrt (L - θ) * Real.sqrt ((n : ℝ) * ρ)) + ρ ≤ ζ := by
  let F := fun ρ : ℝ => (Real.sqrt θ)⁻¹ *
    (ρ + Real.sqrt (L - θ) * Real.sqrt ((n : ℝ) * ρ)) + ρ
  have hc : Continuous F :=
    (continuous_const.mul (continuous_id.add (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))))).add continuous_id
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by
    simpa only [F, mul_zero, Real.sqrt_zero, zero_add, add_zero] using hc.tendsto 0
  have he : ∀ᶠ ρ in 𝓝 (0 : ℝ), F ρ < ζ := ht.eventually (gt_mem_nhds hζ)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ρ / 2, half_pos hρ, (hbound ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hρ)]
  exact half_lt_self hρ

/-- A common residual/Hessian tolerance chosen before any geometric data. -/
def potentialDifferenceSmallBudgetErrorTolerance (n : ℕ) (θ L ζ : ℝ) : ℝ :=
  if h : 0 < ζ then
    Classical.choose (exists_potentialDifferenceSmallBudget_error_tolerance n θ L h)
  else 0

theorem potentialDifferenceSmallBudgetErrorTolerance_spec
    (n : ℕ) (θ L : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    let ρ := potentialDifferenceSmallBudgetErrorTolerance n θ L ζ
    0 < ρ ∧ (Real.sqrt θ)⁻¹ *
      (ρ + Real.sqrt (L - θ) * Real.sqrt ((n : ℝ) * ρ)) + ρ ≤ ζ := by
  simpa only [potentialDifferenceSmallBudgetErrorTolerance, dite_eq_left hζ] using
    Classical.choose_spec (exists_potentialDifferenceSmallBudget_error_tolerance n θ L hζ)

/-- One positive selfsimilarity threshold enforces the full Hessian
budget, the vanishing heat-residual budget and delta<=zeta. -/
theorem exists_potentialDifferenceSmallBudget_threshold (n : ℕ) (Y D L : ℝ)
    {β θ ζ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hζ : 0 < ζ) :
    let ρ := potentialDifferenceSmallBudgetErrorTolerance n θ L ζ
    ∃ δ₀ > 0, δ₀ ≤ min ζ (potentialDifferenceHessianThreshold n Y D β θ L ρ) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, potentialDifferenceHeatError n Y D β θ L δ ≤ ρ := by
  dsimp only
  let ρ := potentialDifferenceSmallBudgetErrorTolerance n θ L ζ
  let cap := min ζ (potentialDifferenceHessianThreshold n Y D β θ L ρ)
  have hρ := (potentialDifferenceSmallBudgetErrorTolerance_spec n θ L hζ).1
  have hcap : 0 < cap := lt_min hζ
    (potentialDifferenceHessianThreshold_spec n Y D L hβ hθ hρ).1
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), potentialDifferenceHeatError n Y D β θ L δ < ρ :=
    (tendsto_potentialDifferenceHeatError_zero n Y D β θ L).eventually (gt_mem_nhds hρ)
  obtain ⟨η, hη, hbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min cap (η / 2), lt_min hcap (half_pos hη), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hη)

/-- The threshold for the actual combined small test budget. -/
def potentialDifferenceSmallBudgetThreshold (n : ℕ) (Y D β θ L ζ : ℝ) : ℝ :=
  if h : 0 < β ∧ 0 < θ ∧ 0 < ζ then
    Classical.choose (exists_potentialDifferenceSmallBudget_threshold n Y D L h.1 h.2.1 h.2.2)
  else 0

theorem potentialDifferenceSmallBudgetThreshold_spec (n : ℕ) (Y D L : ℝ)
    {β θ ζ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) (hζ : 0 < ζ) :
    let ρ := potentialDifferenceSmallBudgetErrorTolerance n θ L ζ
    0 < potentialDifferenceSmallBudgetThreshold n Y D β θ L ζ ∧
      potentialDifferenceSmallBudgetThreshold n Y D β θ L ζ ≤
        min ζ (potentialDifferenceHessianThreshold n Y D β θ L ρ) ∧
      ∀ δ ∈ Ioc (0 : ℝ) (potentialDifferenceSmallBudgetThreshold n Y D β θ L ζ),
        potentialDifferenceHeatError n Y D β θ L δ ≤ ρ := by
  have hh : 0 < β ∧ 0 < θ ∧ 0 < ζ := ⟨hβ, hθ, hζ⟩
  simpa only [potentialDifferenceSmallBudgetThreshold, dite_eq_left hh] using
    Classical.choose_spec (exists_potentialDifferenceSmallBudget_threshold n Y D L hβ hθ hζ)

end RicciFlow.Bamler.Structure
