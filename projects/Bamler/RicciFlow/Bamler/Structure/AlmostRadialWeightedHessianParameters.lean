/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import RicciFlow.Bamler.Structure.SelfsimilarInnerSlab
import RicciFlow.Bamler.Structure.WeightedTensorSoliton
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessianParameters
import Mathlib.Tactic.FunProp

/-! # Numerical parameters for weighted almost-radial Hessian error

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
def almostRadialWeightedHessianError (d : ℕ) (Y ε δ : ℝ) : ℝ :=
  64 * (weightedTensorSolitonError d Y ε δ / ε) +
    64 * (Real.sqrt (δ / ε ^ 2) * Real.sqrt (selfsimilarWeightedEnergyBound d Y ε / ε)) +
    8 * (d : ℝ) ^ 2 *
      (Real.sqrt (strongSplittingExponentialHessianBound d ε 1) *
        Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
          Real.sqrt ((1280 / ε) * (64 / ε) ^ 3)))

theorem tendsto_almostRadialWeightedHessianError_zero (d : ℕ) (Y ε : ℝ) :
    Tendsto (almostRadialWeightedHessianError d Y ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (almostRadialWeightedHessianError d Y ε) := by
    unfold almostRadialWeightedHessianError weightedTensorSolitonError
    fun_prop
  simpa only [almostRadialWeightedHessianError, weightedTensorSolitonError,
    mul_zero, zero_div, Real.sqrt_zero,
    zero_mul, add_zero, zero_add] using hc.tendsto (0 : ℝ)

private theorem exists_radial_weighted_hessian_threshold (d : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, δ₀ ≤ min (weakSplittingDimensionThreshold d) ((min ε (1 / 32)) ^ 2 / 2) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, almostRadialWeightedHessianError d Y ε δ ≤ ε := by
  let cap := min (weakSplittingDimensionThreshold d) ((min ε (1 / 32)) ^ 2 / 2)
  have hcap : 0 < cap := lt_min (weakSplittingDimensionThreshold_spec d).1 (by positivity)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), almostRadialWeightedHessianError d Y ε δ < ε :=
    (tendsto_almostRadialWeightedHessianError_zero d Y ε).eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A dimension/entropy/epsilon-only positive threshold preceding all geometric data. -/
def almostRadialWeightedHessianThreshold (d : ℕ) (Y ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_radial_weighted_hessian_threshold d Y h) else 0

theorem almostRadialWeightedHessianThreshold_spec (d : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialWeightedHessianThreshold d Y ε ∧
      almostRadialWeightedHessianThreshold d Y ε ≤ weakSplittingDimensionThreshold d ∧
      almostRadialWeightedHessianThreshold d Y ε ≤ (min ε (1 / 32)) ^ 2 / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (almostRadialWeightedHessianThreshold d Y ε),
        almostRadialWeightedHessianError d Y ε δ ≤ ε := by
  have hh := Classical.choose_spec (exists_radial_weighted_hessian_threshold d Y hε)
  simp only [almostRadialWeightedHessianThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
