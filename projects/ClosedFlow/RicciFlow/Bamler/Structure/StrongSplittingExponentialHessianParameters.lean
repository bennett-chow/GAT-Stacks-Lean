/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound
import Mathlib.Tactic.FunProp

/-! # Uniform numerical parameters for exponential Hessian estimates -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- The sum of the uniform plain and mixed natural-power exponential energies.
It controls interpolation to all smaller nonnegative real gradient exponents. -/
def strongSplittingExponentialHessianBound (d : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  let D := Real.sqrt (Real.exp (11 * (d : ℝ)))
  let η₀ := min ε (4 : ℝ)⁻¹
  let η := min ε (8 * (n + 2 : ℝ))⁻¹
  D * (1 + 6 * (d : ℝ) / η₀ ^ 2) +
    ((2 : ℝ) ^ (n + 3) + 4 * (n + 2 : ℝ) * (2 ^ 2 + 2 ^ (2 * n + 4))) * D *
      (1 + 6 * (d : ℝ) / η ^ 2) / 2

/-- The radius-normalized error for the summed exponential Hessian estimate.
Cauchy--Schwarz pairs a uniform weighted gradient energy with a small
unweighted coordinate energy. The degree covers all exponents up to epsilon inverse. -/
def strongSplittingExponentialHessianError (d : ℕ) (ε δ : ℝ) : ℝ :=
  let n := Nat.ceil ε⁻¹
  let x := 2 * δ / ε
  let C := (128 * (n + 1 : ℝ) * (2 * n + 3) / ε) * (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)
  (d : ℝ) ^ 3 * (Real.sqrt (strongSplittingExponentialHessianBound d ε n) *
    Real.sqrt (x + Real.sqrt x * Real.sqrt C))

theorem tendsto_strongSplittingExponentialHessianError_zero (d : ℕ) (ε : ℝ) :
    Tendsto (strongSplittingExponentialHessianError d ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (strongSplittingExponentialHessianError d ε) := by
    unfold strongSplittingExponentialHessianError
    fun_prop
  simpa only [strongSplittingExponentialHessianError, mul_zero, zero_div, Real.sqrt_zero,
    zero_mul, add_zero] using hc.tendsto (0 : ℝ)

private theorem exists_exponential_hessian_threshold (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      δ₀ ≤ min (weakSplittingDimensionThreshold d)
        ((min ε (16 * (Nat.ceil ε⁻¹ + 1 : ℝ))⁻¹) ^ 2 / 2) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, strongSplittingExponentialHessianError d ε δ ≤ ε := by
  let cap := min (weakSplittingDimensionThreshold d)
    ((min ε (16 * (Nat.ceil ε⁻¹ + 1 : ℝ))⁻¹) ^ 2 / 2)
  have hcap : 0 < cap := lt_min (weakSplittingDimensionThreshold_spec d).1 (by positivity)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), strongSplittingExponentialHessianError d ε δ < ε :=
    (tendsto_strongSplittingExponentialHessianError_zero d ε).eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- One positive dimension/epsilon-only threshold is chosen before any flow,
radius, coordinate count or real exponent. -/
def strongSplittingExponentialHessianThreshold (d : ℕ) (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_exponential_hessian_threshold d h) else 0

theorem strongSplittingExponentialHessianThreshold_spec (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < strongSplittingExponentialHessianThreshold d ε ∧
      strongSplittingExponentialHessianThreshold d ε ≤ weakSplittingDimensionThreshold d ∧
      strongSplittingExponentialHessianThreshold d ε ≤
        (min ε (16 * (Nat.ceil ε⁻¹ + 1 : ℝ))⁻¹) ^ 2 / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (strongSplittingExponentialHessianThreshold d ε),
        strongSplittingExponentialHessianError d ε δ ≤ ε := by
  have hh := Classical.choose_spec (exists_exponential_hessian_threshold d hε)
  simp only [strongSplittingExponentialHessianThreshold, dite_eq_left hε]
  exact ⟨hh.1, hh.2.1.trans (min_le_left _ _), hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
