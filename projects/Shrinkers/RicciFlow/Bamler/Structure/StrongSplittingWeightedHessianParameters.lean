/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import Mathlib.Tactic.FunProp

/-! # Uniform numerical parameters for unweighted strong Hessian estimates -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- The radius-normalized error after bounding the coordinate count by dimension.
The chosen natural degree covers every exponent up to epsilon inverse. -/
def strongSplittingWeightedHessianError (d : ℕ) (ε δ : ℝ) : ℝ :=
  let n := Nat.ceil ε⁻¹
  let x := 2 * δ / ε
  let C := (128 * (n + 1 : ℝ) * (2 * n + 3) / ε) * (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)
  let D := ((2 : ℝ) ^ (2 * n + 3) + (2 * n + 2 : ℝ) * 4 + (2 : ℝ) ^ (4 * n + 4)) / 2
  (d : ℝ) ^ 3 * (Real.sqrt (x + Real.sqrt x * Real.sqrt D) *
    Real.sqrt (x + Real.sqrt x * Real.sqrt C))

theorem tendsto_strongSplittingWeightedHessianError_zero (d : ℕ) (ε : ℝ) :
    Tendsto (strongSplittingWeightedHessianError d ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (strongSplittingWeightedHessianError d ε) := by
    unfold strongSplittingWeightedHessianError
    fun_prop
  simpa only [strongSplittingWeightedHessianError, mul_zero, zero_div, Real.sqrt_zero,
    zero_mul, add_zero] using hc.tendsto (0 : ℝ)

private theorem exists_weighted_hessian_threshold (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      δ₀ ≤ min (weakSplittingDimensionThreshold d)
        ((min ε (16 * (Nat.ceil ε⁻¹ + 1 : ℝ))⁻¹) ^ 2 / 2) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, strongSplittingWeightedHessianError d ε δ ≤ ε := by
  let cap := min (weakSplittingDimensionThreshold d)
    ((min ε (16 * (Nat.ceil ε⁻¹ + 1 : ℝ))⁻¹) ^ 2 / 2)
  have hcap : 0 < cap := lt_min (weakSplittingDimensionThreshold_spec d).1 (by positivity)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), strongSplittingWeightedHessianError d ε δ < ε :=
    (tendsto_strongSplittingWeightedHessianError_zero d ε).eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- One positive dimension/epsilon-only threshold is chosen before any flow,
radius, coordinate count or real exponent. -/
def strongSplittingWeightedHessianThreshold (d : ℕ) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_weighted_hessian_threshold d h) else 0

theorem strongSplittingWeightedHessianThreshold_spec (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < strongSplittingWeightedHessianThreshold d ε ∧
      strongSplittingWeightedHessianThreshold d ε ≤ weakSplittingDimensionThreshold d ∧
      strongSplittingWeightedHessianThreshold d ε ≤
        (min ε (16 * (Nat.ceil ε⁻¹ + 1 : ℝ))⁻¹) ^ 2 / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (strongSplittingWeightedHessianThreshold d ε),
        strongSplittingWeightedHessianError d ε δ ≤ ε := by
  have hh := Classical.choose_spec (exists_weighted_hessian_threshold d hε)
  simp only [strongSplittingWeightedHessianThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
