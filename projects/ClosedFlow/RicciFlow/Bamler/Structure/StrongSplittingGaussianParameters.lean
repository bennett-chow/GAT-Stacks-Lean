/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGaussianCoefficients
import Mathlib.Tactic.FunProp

/-! # Uniform numerical parameters for Gaussian moment closeness -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace RicciFlow.Bamler.Structure

private theorem exists_gaussian_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∃ η > 0, η ≤ ε ∧
      4 * (Nat.ceil ε⁻¹ + 1 : ℝ) ≤ η⁻¹ ∧
      δ₀ ≤ min (η ^ 2 / 32) (η ^ 3 / (9 * ((3 : ℝ) ^ η⁻¹) ^ 2)) ∧
      ∀ m ≤ Nat.ceil ε⁻¹, strongSplittingGaussianErrorCoeff ε m * (η + Real.sqrt η) ≤ ε := by
  let N := Nat.ceil ε⁻¹
  let C := ∑ m ∈ Finset.range (N + 1), strongSplittingGaussianErrorCoeff ε m
  have hc : Continuous (fun η : ℝ => C * (η + Real.sqrt η)) := by fun_prop
  have ht : ∀ᶠ η in 𝓝 (0 : ℝ), C * (η + Real.sqrt η) < ε := by
    have hh := hc.tendsto (0 : ℝ)
    simp only [Real.sqrt_zero, add_zero, mul_zero] at hh
    exact hh.eventually (gt_mem_nhds hε)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  let η := min (ε / 2) (min (4 * (N + 1 : ℝ))⁻¹ (ρ / 2))
  have hη : 0 < η := lt_min (half_pos hε) (lt_min (by positivity) (half_pos hρ))
  have hηε : η ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hηcap : η ≤ (4 * (N + 1 : ℝ))⁻¹ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hηρ : η < ρ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have herror : C * (η + Real.sqrt η) ≤ ε := (hbound (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact hηρ)).le
  have hcap : 0 < min (η ^ 2 / 32) (η ^ 3 / (9 * ((3 : ℝ) ^ η⁻¹) ^ 2)) := by
    have he : 0 < (3 : ℝ) ^ η⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨_, hcap, η, hη, hηε, ?_, le_rfl, ?_⟩
  · simpa only [inv_inv] using inv_anti₀ hη hηcap
  · intro m hm
    have hterm : strongSplittingGaussianErrorCoeff ε m ≤ C :=
      Finset.single_le_sum (fun j _ => strongSplittingGaussianErrorCoeff_nonneg hε j)
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm))
    exact (mul_le_mul_of_nonneg_right hterm (add_nonneg hη.le (Real.sqrt_nonneg _))).trans herror

/-- A positive epsilon-only Gram threshold, with one inner scale controlling
all required Gaussian moment coefficients simultaneously. -/
def strongSplittingGaussianThreshold (ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_gaussian_threshold h) else 0

theorem strongSplittingGaussianThreshold_spec {ε : ℝ} (hε : 0 < ε) :
    0 < strongSplittingGaussianThreshold ε ∧ ∃ η > 0, η ≤ ε ∧
      4 * (Nat.ceil ε⁻¹ + 1 : ℝ) ≤ η⁻¹ ∧
      strongSplittingGaussianThreshold ε ≤
        min (η ^ 2 / 32) (η ^ 3 / (9 * ((3 : ℝ) ^ η⁻¹) ^ 2)) ∧
      ∀ m ≤ Nat.ceil ε⁻¹, strongSplittingGaussianErrorCoeff ε m * (η + Real.sqrt η) ≤ ε := by
  simpa only [strongSplittingGaussianThreshold, dite_eq_left hε] using
    Classical.choose_spec (exists_gaussian_threshold hε)

end RicciFlow.Bamler.Structure
