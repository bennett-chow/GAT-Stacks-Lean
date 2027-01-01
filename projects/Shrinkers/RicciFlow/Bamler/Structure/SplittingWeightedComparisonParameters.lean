/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedComparisonCoefficient
import RicciFlow.Bamler.Structure.DistanceExpansionIterationConstants

/-! # Parameters for arbitrary-exponent comparison in the splitting argument -/

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- The allowed pole gap depends only on dimension and the two exponents.
Absolute values make the definition positive even outside the valid exponent range. -/
def splittingWeightedComparisonGap (n : ℕ) (η₁ η₂ : ℝ) : ℝ :=
  let Q := 32 * (((1 - η₂) / (1 - η₁)) / (1 - (1 - η₂) / (1 - η₁))) *
    (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2
  min (1 / 4) (1 / (8 * (1 + |Q|)))

theorem splittingWeightedComparisonGap_spec (n : ℕ) (η₁ η₂ : ℝ) :
    0 < splittingWeightedComparisonGap n η₁ η₂ ∧
    splittingWeightedComparisonGap n η₁ η₂ ≤ 1 / 4 ∧
    32 * (((1 - η₂) / (1 - η₁)) / (1 - (1 - η₂) / (1 - η₁))) *
      (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 *
        (4 * splittingWeightedComparisonGap n η₁ η₂) ≤ 1 := by
  let Q := 32 * (((1 - η₂) / (1 - η₁)) / (1 - (1 - η₂) / (1 - η₁))) *
    (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2
  let κ := splittingWeightedComparisonGap n η₁ η₂
  have hk : 0 < κ := by dsimp [κ, splittingWeightedComparisonGap]; positivity
  have hκ : κ ≤ 1 / (8 * (1 + |Q|)) := min_le_right _ _
  have hm := (le_div_iff₀ (by positivity : 0 < 8 * (1 + |Q|))).mp hκ
  have hab := mul_le_mul_of_nonneg_right (le_abs_self Q) hk.le
  refine ⟨hk, min_le_left _ _, ?_⟩
  change Q * (4 * κ) ≤ 1
  nlinarith only [hm, hab, hk]

/-- Normalized transport budget at the comparison time T-kappa*theta. -/
def splittingWeightedComparisonTransport (n : ℕ) (Y D θ η₁ η₂ : ℝ) : ℝ≥0 :=
  ⟨4 * distanceExpansionBound n (Y + 1) (2 * D)
      (splittingWeightedComparisonGap n η₁ η₂ * θ) / Real.sqrt |θ|,
    div_nonneg (mul_nonneg (by norm_num) (distanceExpansionBound_pos _ _ _ _).le)
      (Real.sqrt_nonneg _)⟩

/-- Both poles use the same normalized terminal-time budget. -/
def splittingWeightedComparisonTerminal (n : ℕ) (η₁ η₂ : ℝ) : ℝ≥0 :=
  ⟨4 * splittingWeightedComparisonGap n η₁ η₂,
    mul_nonneg (by norm_num) (splittingWeightedComparisonGap_spec n η₁ η₂).1.le⟩

/-- The weighted comparison coefficient is independent of interval length. -/
def splittingWeightedComparisonBound (n : ℕ) (Y D θ η₁ η₂ : ℝ) : ℝ :=
  weightedKernelComparisonConstant n η₂ η₁ (-1) (Y + 1)
    (splittingWeightedComparisonTransport n Y D θ η₁ η₂)
    (splittingWeightedComparisonTerminal n η₁ η₂)
    (splittingWeightedComparisonTerminal n η₁ η₂)

theorem splittingWeightedComparisonBound_pos (n : ℕ) (Y D θ η₁ η₂ : ℝ) :
    0 < splittingWeightedComparisonBound n Y D θ η₁ η₂ :=
  weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _

/-- The length cap controls scalar curvature and the later entropy band;
the other cap preserves the literal source reference time T-10. -/
def splittingWeightedComparisonThreshold (n : ℕ) (Y D θ L η₁ η₂ : ℝ) : ℝ :=
  min (distanceExpansionThreshold n (Y + 1) (2 * D)
    (splittingWeightedComparisonGap n η₁ η₂ * θ)) (min (1 / 10) (1 / (2 + |L|)))

theorem splittingWeightedComparisonThreshold_pos (n : ℕ) (Y D L η₁ η₂ : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    0 < splittingWeightedComparisonThreshold n Y D θ L η₁ η₂ := by
  have hp := (distanceExpansionThreshold_pos_le n (Y + 1) (2 * D)
    (mul_pos (splittingWeightedComparisonGap_spec n η₁ η₂).1 hθ)).1
  unfold splittingWeightedComparisonThreshold
  positivity

/-- The same comparison time works on the whole requested band, and
small original pole gaps give the required small normalized terminal gap. -/
theorem splitting_weighted_comparison_time_budgets {T U s κ θ L : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4)) (hθ : 0 < θ)
    (hgap : U - T ≤ κ * θ) (hs : s ∈ Icc (T - L) (T - θ)) :
    let v := T - κ * θ
    θ / 2 ≤ v - s ∧ v - s ≤ L ∧ s < v ∧ v < T ∧
      U - v ≤ (4 * κ) * (v - s) ∧
      1 ≤ (2 / Real.sqrt θ) * Real.sqrt (v - s) := by
  let v := T - κ * θ
  have hκθ := mul_pos hκ.1 hθ
  have hquarter := mul_le_mul_of_nonneg_right hκ.2 hθ.le
  have hhalf : θ / 2 ≤ v - s := by dsimp only [v]; linarith only [hs.2, hquarter, hθ]
  have hupper : v - s ≤ L := by dsimp only [v]; linarith only [hs.1, hκθ]
  have hΔ := (div_pos hθ (by norm_num : (0 : ℝ) < 2)).trans_le hhalf
  have hlate : U - v ≤ (4 * κ) * (v - s) := by
    have hm := mul_le_mul_of_nonneg_left hhalf hκ.1.le
    dsimp only [v] at hm ⊢
    nlinarith only [hm, hgap]
  have hsqrt : 1 ≤ (2 / Real.sqrt θ) * Real.sqrt (v - s) := by
    have hroot := Real.sqrt_pos.mpr hθ
    have h0 := Real.sqrt_nonneg (v - s)
    have h1 := Real.sq_sqrt hθ.le
    have h2 := Real.sq_sqrt hΔ.le
    have hh : Real.sqrt θ ≤ 2 * Real.sqrt (v - s) := by
      nlinarith only [hhalf, hroot, h0, h1, h2]
    rw [div_mul_eq_mul_div]
    exact (one_le_div hroot).mpr hh
  exact ⟨hhalf, hupper, sub_pos.mp hΔ, sub_lt_self T hκθ, hlate, hsqrt⟩

end RicciFlow.Bamler.Structure
