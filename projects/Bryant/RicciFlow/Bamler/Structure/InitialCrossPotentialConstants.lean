/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CrossPotentialMean
import RicciFlow.Bamler.Structure.DistanceExpansionInitialBand
import RicciFlow.Bamler.Entropy.NashLowerTransport

/-! # Initial cross-potential budgets independent of the good-time cutoff -/

set_option autoImplicit false
noncomputable section
open Set
open RicciFlow.Bamler.Entropy
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- A comparison time chosen only from dimension and the original separation
budget. It is independent of the later cutoff used to detect small curvature. -/
def initialCrossPotentialCutoff (n : ℕ) (β : ℝ) : ℝ :=
  min (|β| / 2) (min (1 / 4) (1 / (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2)))

theorem initialCrossPotentialCutoff_nonneg (n : ℕ) (β : ℝ) :
    0 ≤ initialCrossPotentialCutoff n β := by
  unfold initialCrossPotentialCutoff
  positivity

/-- The fixed cutoff meets both the temporal and normalized power conditions. -/
theorem initialCrossPotentialCutoff_pos_le (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < initialCrossPotentialCutoff n β ∧ initialCrossPotentialCutoff n β ≤ β / 2 ∧
      initialCrossPotentialCutoff n β ≤ 1 / 4 ∧
      64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 *
        initialCrossPotentialCutoff n β ≤ 1 := by
  have hc : (0 : ℝ) < kernelProfileLipschitz n 1 (-1) :=
    (NNReal.coe_pos).mpr (kernelProfileLipschitz_pos n (by norm_num) (-1))
  have hd : 0 < 64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 := by positivity
  have hθ : 0 < initialCrossPotentialCutoff n β := by
    unfold initialCrossPotentialCutoff
    rw [abs_of_pos hβ]
    positivity
  have hβ' : initialCrossPotentialCutoff n β ≤ β / 2 := by
    simpa only [initialCrossPotentialCutoff, abs_of_pos hβ] using
      (min_le_left (|β| / 2) (min (1 / 4)
        (1 / (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2))))
  have ht := min_le_right (|β| / 2) (min (1 / 4 : ℝ)
    (1 / (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2)))
  have hh := (le_div_iff₀ hd).mp (ht.trans (min_le_right _ _))
  have hh' : initialCrossPotentialCutoff n β *
      (64 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2) ≤ 1 := hh
  rw [mul_comm] at hh'
  exact ⟨hθ, hβ', ht.trans (min_le_left _ _), hh'⟩

/-- The normalized transport budget at the fixed comparison time. -/
def initialCrossPotentialTransportBudget (n : ℕ) (Y D β : ℝ) : ℝ≥0 :=
  ⟨2 * distanceExpansionBound n Y D (initialCrossPotentialCutoff n β),
    mul_nonneg (by norm_num) (distanceExpansionBound_pos _ _ _ _).le⟩

/-- Upper budget for the later terminal gap. -/
def initialCrossPotentialLateBudget (β : ℝ) : ℝ≥0 := ⟨2 * |β⁻¹| + 1, by positivity⟩

/-- Small upper budget for the first terminal gap. -/
def initialCrossPotentialEarlyBudget (n : ℕ) (β : ℝ) : ℝ≥0 :=
  ⟨2 * initialCrossPotentialCutoff n β,
    mul_nonneg (by norm_num) (initialCrossPotentialCutoff_nonneg n β)⟩

/-- Positive initial-moment coefficient, chosen before geometric data. -/
def initialCrossPotentialBound (n : ℕ) (Y D β : ℝ) : ℝ :=
  max 1 (((n : ℝ) / 2 + Real.log (kernelPowerComparisonOrConstant n (1 / 2) (-1) Y
      (initialCrossPotentialTransportBudget n Y D β) (initialCrossPotentialLateBudget β)
      (initialCrossPotentialEarlyBudget n β)) +
    (n : ℝ) / 2 * Real.log (4 * Real.pi * (1 + initialCrossPotentialEarlyBudget n β))) /
      (1 / 2))

theorem initialCrossPotentialBound_pos (n : ℕ) (Y D β : ℝ) :
    0 < initialCrossPotentialBound n Y D β := zero_lt_one.trans_le (le_max_left _ _)

/-- A nonnegative lower-entropy budget for the later pole at its unit anchor. -/
def initialCrossEntropyBound (n : ℕ) (Y D β : ℝ) : ℝ :=
  max 0 (nashTransportLowerBudget n (-1) Y
    (initialCrossPotentialTransportBudget n Y D β) (initialCrossPotentialLateBudget β))

theorem initialCrossEntropyBound_nonneg (n : ℕ) (Y D β : ℝ) :
    0 ≤ initialCrossEntropyBound n Y D β := le_max_left _ _

/-- The sole new selfsimilarity threshold is the selected distance threshold. -/
def initialCrossPotentialThreshold (n : ℕ) (Y D β : ℝ) : ℝ :=
  distanceExpansionThreshold n Y D (initialCrossPotentialCutoff n β)

theorem initialCrossPotentialThreshold_pos_le (n : ℕ) (Y D : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < initialCrossPotentialThreshold n Y D β ∧
      initialCrossPotentialThreshold n Y D β ≤ β / 8 := by
  have hθ := initialCrossPotentialCutoff_pos_le n hβ
  have hh := distanceExpansionThreshold_pos_le n Y D hθ.1
  refine ⟨hh.1, ?_⟩
  change distanceExpansionThreshold n Y D (initialCrossPotentialCutoff n β) ≤ β / 8
  linarith only [hh.2, hθ.2.1, hβ]

/-- Pure time and square-root estimates for the fixed unit-scale comparison. -/
theorem initial_cross_potential_time_budgets {T U θ β : ℝ}
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4)) (hβ : 0 < β)
    (hgap : U - T ≤ β⁻¹) :
    let u := T - 1
    let q := T - θ
    1 / 2 ≤ q - u ∧ q - u ≤ 1 ∧ u < q ∧ q < T ∧
      U - q ≤ (2 * β⁻¹ + 1) * (q - u) ∧
      T - q ≤ (2 * θ) * (q - u) ∧ 1 ≤ 2 * Real.sqrt (q - u) := by
  let u := T - 1
  let q := T - θ
  have hhalf : (1 / 2 : ℝ) ≤ q - u := by dsimp only [q, u]; linarith only [hθ.2]
  have hupper : q - u ≤ 1 := by dsimp only [q, u]; linarith only [hθ.1]
  have hpos : 0 < q - u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hhalf
  have hinv : 0 < β⁻¹ := inv_pos.mpr hβ
  have hm := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * β⁻¹ by positivity)
  have hm' := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * θ by linarith only [hθ.1])
  have hlate : U - q ≤ (2 * β⁻¹ + 1) * (q - u) := by
    dsimp only [q, u] at hm ⊢
    nlinarith only [hm, hgap, hθ.2]
  have hearly : T - q ≤ (2 * θ) * (q - u) := by
    dsimp only [q, u] at hm' ⊢
    linarith only [hm']
  have hsqrt : 1 ≤ 2 * Real.sqrt (q - u) := by
    have hs := Real.sq_sqrt hpos.le
    have hn := Real.sqrt_nonneg (q - u)
    nlinarith only [hs, hn, hhalf]
  exact ⟨hhalf, hupper, sub_pos.mp hpos, sub_lt_self T hθ.1, hlate, hearly, hsqrt⟩

end RicciFlow.Bamler.Structure
