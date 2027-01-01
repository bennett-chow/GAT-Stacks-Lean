/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import Mathlib.Tactic.FunProp

/-! # Numerical parameters for unweighted almost-radial Hessian error

The geometric estimate is a separate dependency. These numerical choices
combine the two time-weighted curvature errors with the summed coordinate
Hessian remainder; they assume no geometric conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- Prospective radius-normalized error from soliton, Ricci and coordinate Hessians. -/
def almostRadialHessianError (d : ℕ) (ε δ : ℝ) : ℝ :=
  64 * δ / ε + 64 * δ / ε ^ 2 +
    8 * (d : ℝ) ^ 2 * Real.sqrt (2 * δ / ε) * Real.sqrt ((128 * 3 / ε) * (32 / ε))

theorem tendsto_almostRadialHessianError_zero (d : ℕ) (ε : ℝ) :
    Tendsto (almostRadialHessianError d ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (almostRadialHessianError d ε) := by
    unfold almostRadialHessianError
    fun_prop
  simpa only [almostRadialHessianError, mul_zero, zero_div, Real.sqrt_zero,
    zero_mul, add_zero] using hc.tendsto (0 : ℝ)

private theorem exists_radial_hessian_threshold (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ min (weakSplittingDimensionThreshold d) ((min ε (16 : ℝ)⁻¹) ^ 2 / 2) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, almostRadialHessianError d ε δ ≤ ε := by
  let cap := min (weakSplittingDimensionThreshold d) ((min ε (16 : ℝ)⁻¹) ^ 2 / 2)
  have hcap : 0 < cap := lt_min (weakSplittingDimensionThreshold_spec d).1 (by positivity)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), almostRadialHessianError d ε δ < ε :=
    (tendsto_almostRadialHessianError_zero d ε).eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A dimension/epsilon-only positive threshold preceding all geometric data. -/
def almostRadialHessianThreshold (d : ℕ) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_radial_hessian_threshold d h) else 0

theorem almostRadialHessianThreshold_spec (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialHessianThreshold d ε ∧
      almostRadialHessianThreshold d ε ≤ weakSplittingDimensionThreshold d ∧
      almostRadialHessianThreshold d ε ≤ (min ε (16 : ℝ)⁻¹) ^ 2 / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (almostRadialHessianThreshold d ε),
        almostRadialHessianError d ε δ ≤ ε := by
  have hh := Classical.choose_spec (exists_radial_hessian_threshold d hε)
  simp only [almostRadialHessianThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
