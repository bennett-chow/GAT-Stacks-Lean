/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import RicciFlow.Bamler.Structure.WeightedScalarSoliton
import RicciFlow.Bamler.Structure.WeightedTraceSoliton
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessianParameters
import Mathlib.Tactic.FunProp

/-! # Numerical parameters for weighted ordinary radial time error

The potential and coordinate time estimates are separate geometric dependencies.
This module proves only the vanishing coefficient and its uniform threshold.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- Prospective normalized error from the ordinary potential-time and coordinate terms. -/
def almostRadialWeightedTimeError (d : ℕ) (Y ε δ : ℝ) : ℝ :=
  4 * (weightedScalarSolitonError d Y δ / ε + weightedTraceSolitonError d Y ε δ +
    Real.sqrt ((d : ℝ) * δ) * Real.sqrt (Real.exp ((d : ℝ) + 1) / ε) / ε) +
    2 * (d : ℝ) * Real.sqrt ((d : ℝ) / ε) *
      Real.sqrt (Real.sqrt (strongSplittingExponentialHessianBound d ε 1) *
        Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
          Real.sqrt ((1280 / ε) * (64 / ε) ^ 3)))

theorem tendsto_almostRadialWeightedTimeError_zero (d : ℕ) (Y ε : ℝ) :
    Tendsto (almostRadialWeightedTimeError d Y ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (almostRadialWeightedTimeError d Y ε) := by
    unfold almostRadialWeightedTimeError weightedScalarSolitonError weightedTraceSolitonError
    fun_prop
  simpa only [almostRadialWeightedTimeError, weightedScalarSolitonError, weightedTraceSolitonError,
    mul_zero, zero_div, Real.sqrt_zero,
    zero_mul, add_zero, zero_add] using hc.tendsto (0 : ℝ)

private theorem exists_radial_weighted_time_threshold (d : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ min (weakSplittingDimensionThreshold d) ((min ε (1 / 32)) ^ 2 / 2) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, almostRadialWeightedTimeError d Y ε δ ≤ ε := by
  let cap := min (weakSplittingDimensionThreshold d) ((min ε (1 / 32)) ^ 2 / 2)
  have hcap : 0 < cap := lt_min (weakSplittingDimensionThreshold_spec d).1 (by positivity)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), almostRadialWeightedTimeError d Y ε δ < ε :=
    (tendsto_almostRadialWeightedTimeError_zero d Y ε).eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A dimension/entropy/epsilon-only positive threshold preceding all geometric data. -/
def almostRadialWeightedTimeThreshold (d : ℕ) (Y ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_radial_weighted_time_threshold d Y h) else 0

theorem almostRadialWeightedTimeThreshold_spec (d : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialWeightedTimeThreshold d Y ε ∧
      almostRadialWeightedTimeThreshold d Y ε ≤ weakSplittingDimensionThreshold d ∧
      almostRadialWeightedTimeThreshold d Y ε ≤ (min ε (1 / 32)) ^ 2 / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (almostRadialWeightedTimeThreshold d Y ε),
        almostRadialWeightedTimeError d Y ε δ ≤ ε := by
  have hh := Classical.choose_spec (exists_radial_weighted_time_threshold d Y hε)
  simp only [almostRadialWeightedTimeThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
