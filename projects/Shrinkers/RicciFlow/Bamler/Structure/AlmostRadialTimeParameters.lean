/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound

/-! # A dimension-only threshold for the fourth radial error

Exact coefficients for the potential and coordinate-square time estimates.
Their geometric assembly is separate from this numerical parameter selection.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- The radius-normalized sum of the potential and coordinate time errors. -/
def almostRadialTimeError (n : ℕ) (ε δ : ℝ) : ℝ :=
  4 * (δ / ε + Real.sqrt ((n : ℝ) * δ) / ε +
    Real.sqrt ((n : ℝ) * δ / ε) / ε) +
    4 * (n : ℝ) * Real.sqrt (2 * (n : ℝ) * δ / ε) / ε

/-- The full real limit is zero, including zero band parameter and dimension. -/
theorem tendsto_almostRadialTimeError_zero (n : ℕ) (ε : ℝ) :
    Tendsto (almostRadialTimeError n ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (almostRadialTimeError n ε) := by
    unfold almostRadialTimeError
    fun_prop
  simpa only [almostRadialTimeError, mul_zero, zero_div, Real.sqrt_zero,
    add_zero, zero_mul] using hc.tendsto (0 : ℝ)

private theorem exists_radial_time_threshold (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      δ₀ ≤ min (weakSplittingDimensionThreshold n) ((min ε (1 / 2)) ^ 2 / 32) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, almostRadialTimeError n ε δ ≤ ε := by
  let cap := min (weakSplittingDimensionThreshold n) ((min ε (1 / 2)) ^ 2 / 32)
  have hcap : 0 < cap := lt_min (weakSplittingDimensionThreshold_spec n).1 (by positivity)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), almostRadialTimeError n ε δ < ε :=
    (tendsto_almostRadialTimeError_zero n ε).eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A dimension/band threshold, positive for positive epsilon and zero otherwise. -/
def almostRadialTimeThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_radial_time_threshold n h) else 0

/-- Dimension and moment caps and the time-error bound, including the threshold endpoint. -/
theorem almostRadialTimeThreshold_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialTimeThreshold n ε ∧
      almostRadialTimeThreshold n ε ≤ weakSplittingDimensionThreshold n ∧
      almostRadialTimeThreshold n ε ≤ (min ε (1 / 2)) ^ 2 / 32 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (almostRadialTimeThreshold n ε),
        almostRadialTimeError n ε δ ≤ ε := by
  have hh := Classical.choose_spec (exists_radial_time_threshold n hε)
  simp only [almostRadialTimeThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
