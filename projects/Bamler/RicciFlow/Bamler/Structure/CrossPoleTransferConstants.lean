/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled
import RicciFlow.Bamler.Structure.DistanceExpansionInitialBand

/-! # Uniform constants for transferring later-pole soliton errors -/

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- A fixed positive exponent below the weighted almost-soliton limit. -/
def crossPoleTransferExponent (n : ℕ) : ℝ := 1 / (10240 * ((n : ℝ) + 2))

theorem crossPoleTransferExponent_spec (n : ℕ) :
    crossPoleTransferExponent n ∈ Ioo (0 : ℝ) 1 ∧
    crossPoleTransferExponent n ≤ 1 / (5120 * ((n : ℝ) + 2)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 0 < 10240 * ((n : ℝ) + 2) := by positivity
  refine ⟨⟨by unfold crossPoleTransferExponent; positivity, ?_⟩, ?_⟩
  · exact (div_lt_one hd).mpr (by linarith only [hn])
  · unfold crossPoleTransferExponent
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hn])

/-- The comparison time is closer to the first pole than the target cutoff.
Its final term enforces normalized power smallness for the fixed exponent. -/
def crossPoleTransferCutoff (n : ℕ) (β θ : ℝ) : ℝ :=
  min (|β| / 2) (min (|θ| / 2) (min (1 / 4)
    (|θ| * crossPoleTransferExponent n /
      (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2))))

theorem crossPoleTransferCutoff_nonneg (n : ℕ) (β θ : ℝ) :
    0 ≤ crossPoleTransferCutoff n β θ := by
  have hα := (crossPoleTransferExponent_spec n).1.1
  unfold crossPoleTransferCutoff
  positivity

theorem crossPoleTransferCutoff_pos_le (n : ℕ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) :
    0 < crossPoleTransferCutoff n β θ ∧ crossPoleTransferCutoff n β θ ≤ β / 2 ∧
    crossPoleTransferCutoff n β θ ≤ θ / 2 ∧ crossPoleTransferCutoff n β θ ≤ 1 / 4 ∧
    64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 * crossPoleTransferCutoff n β θ ≤
      θ * crossPoleTransferExponent n := by
  have hα := (crossPoleTransferExponent_spec n).1.1
  have hc : (0 : ℝ) < kernelProfileLipschitz n 1 (-1) :=
    NNReal.coe_pos.mpr (kernelProfileLipschitz_pos n (by norm_num) (-1))
  have hd : 0 < 64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 := by positivity
  have hpos : 0 < crossPoleTransferCutoff n β θ := by
    unfold crossPoleTransferCutoff
    rw [abs_of_pos hβ, abs_of_pos hθ]
    positivity
  have hb : crossPoleTransferCutoff n β θ ≤ β / 2 := by
    simpa only [crossPoleTransferCutoff, abs_of_pos hβ] using
      (min_le_left (|β| / 2) (min (|θ| / 2) (min (1 / 4)
        (|θ| * crossPoleTransferExponent n /
          (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2)))))
  have hh : crossPoleTransferCutoff n β θ ≤ min (θ / 2) (min (1 / 4)
      (θ * crossPoleTransferExponent n /
        (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2))) := by
    simpa only [crossPoleTransferCutoff, abs_of_pos hθ] using
      (min_le_right (|β| / 2) (min (|θ| / 2) (min (1 / 4)
        (|θ| * crossPoleTransferExponent n /
          (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2)))))
  have hsmall := (le_div_iff₀ hd).mp
    (hh.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨hpos, hb, hh.trans (min_le_left _ _),
    hh.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  simpa only [mul_comm] using hsmall

/-- Transport budget normalized by the smallest comparison gap. -/
def crossPoleTransferTransportBudget (n : ℕ) (Y D β θ : ℝ) : ℝ≥0 :=
  ⟨2 * distanceExpansionBound n Y D (crossPoleTransferCutoff n β θ) / Real.sqrt |θ|,
    div_nonneg (mul_nonneg (by norm_num) (distanceExpansionBound_pos _ _ _ _).le)
      (Real.sqrt_nonneg _)⟩

/-- Later-pole terminal-gap budget. -/
def crossPoleTransferLateBudget (β θ : ℝ) : ℝ≥0 :=
  ⟨2 * (|β⁻¹| + 1) / |θ|, by positivity⟩

/-- Earlier-pole terminal-gap budget. -/
def crossPoleTransferEarlyBudget (n : ℕ) (β θ : ℝ) : ℝ≥0 :=
  ⟨2 * crossPoleTransferCutoff n β θ / |θ|,
    div_nonneg (mul_nonneg (by norm_num) (crossPoleTransferCutoff_nonneg n β θ))
      (abs_nonneg θ)⟩

/-- The measure-transfer coefficient is fixed before any geometric data. -/
def crossPoleTransferBound (n : ℕ) (Y D β θ : ℝ) : ℝ :=
  weightedKernelComparisonConstant n (crossPoleTransferExponent n) 0 (-1) Y
    (crossPoleTransferTransportBudget n Y D β θ) (crossPoleTransferLateBudget β θ)
    (crossPoleTransferEarlyBudget n β θ)

theorem crossPoleTransferBound_pos (n : ℕ) (Y D β θ : ℝ) :
    0 < crossPoleTransferBound n Y D β θ := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _

/-- The distance threshold at the selected comparison time. -/
def crossPoleTransferThreshold (n : ℕ) (Y D β θ : ℝ) : ℝ :=
  distanceExpansionThreshold n Y D (crossPoleTransferCutoff n β θ)

theorem crossPoleTransferThreshold_pos_le (n : ℕ) (Y D : ℝ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) :
    0 < crossPoleTransferThreshold n Y D β θ ∧
    crossPoleTransferThreshold n Y D β θ ≤ β / 8 ∧
    crossPoleTransferThreshold n Y D β θ ≤ θ / 8 := by
  have hσ := crossPoleTransferCutoff_pos_le n hβ hθ
  have hd := distanceExpansionThreshold_pos_le n Y D hσ.1
  refine ⟨hd.1, ?_, ?_⟩
  · change distanceExpansionThreshold n Y D (crossPoleTransferCutoff n β θ) ≤ β / 8
    linarith only [hd.2, hσ.2.1, hβ]
  · change distanceExpansionThreshold n Y D (crossPoleTransferCutoff n β θ) ≤ θ / 8
    linarith only [hd.2, hσ.2.2.1, hθ]

/-- The selected comparison gap makes the weighted power comparison valid. -/
theorem crossPoleTransfer_power_small (n : ℕ) {β θ : ℝ}
    (hβ : 0 < β) (hθ : 0 < θ) :
    32 * (((1 - crossPoleTransferExponent n) / (1 - 0)) /
      (1 - (1 - crossPoleTransferExponent n) / (1 - 0))) *
        (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 * crossPoleTransferEarlyBudget n β θ ≤ 1 := by
  let α := crossPoleTransferExponent n
  let c : ℝ := kernelProfileLipschitz n 1 (-1)
  let σ := crossPoleTransferCutoff n β θ
  have hα := (crossPoleTransferExponent_spec n).1
  have hσ := crossPoleTransferCutoff_pos_le n hβ hθ
  change 32 * (((1 - α) / (1 - 0)) / (1 - (1 - α) / (1 - 0))) * c ^ 2 *
    (2 * σ / |θ|) ≤ 1
  rw [abs_of_pos hθ]
  have he : 32 * (((1 - α) / (1 - 0)) / (1 - (1 - α) / (1 - 0))) * c ^ 2 *
      (2 * σ / θ) = (1 - α) * (64 * c ^ 2 * σ) / (θ * α) := by
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (mul_pos hθ hα.1)).mpr
  have hm : (1 - α) * (64 * c ^ 2 * σ) ≤ 64 * c ^ 2 * σ :=
    mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) hσ.1.le)
      (by linarith only [hα.1])
  simpa only [one_mul] using hm.trans hσ.2.2.2.2

end RicciFlow.Bamler.Structure
