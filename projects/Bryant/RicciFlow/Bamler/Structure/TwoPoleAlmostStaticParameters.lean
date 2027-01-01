/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InitialCrossPotentialConstants
import RicciFlow.Bamler.Structure.CrossPotentialPropagation
import RicciFlow.Bamler.Structure.CrossPoleTransferConstants
import RicciFlow.Bamler.Structure.CrossPoleSolitonParameters
import RicciFlow.Bamler.Structure.AlmostStaticGoodTime

/-! # Uniform numerical data for the two-pole almost-static theorem -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The propagated later potential mean depends only on the original data. -/
def almostStaticPotentialBound (n : ℕ) (Y D β : ℝ) : ℝ :=
  crossPotentialPropagationBound (initialCrossPotentialBound n Y D β)
    (initialCrossEntropyBound n Y D β) β

theorem almostStaticPotentialBound_pos (n : ℕ) (Y D : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < almostStaticPotentialBound n Y D β :=
  crossPotentialPropagationBound_pos (initialCrossPotentialBound_pos _ _ _ _).le
    (initialCrossEntropyBound_nonneg _ _ _ _) hβ

/-- The first-pole good-time scalar coefficient has no good-time cutoff dependence. -/
def almostStaticScalarCoefficient (n : ℕ) (Y D β : ℝ) : ℝ :=
  2 * (almostStaticPotentialBound n Y D β + initialCrossEntropyBound n Y D β + 1) / β

theorem almostStaticScalarCoefficient_pos (n : ℕ) (Y D : ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < almostStaticScalarCoefficient n Y D β := by
  have hA := almostStaticPotentialBound_pos n Y D hβ
  have hY := initialCrossEntropyBound_nonneg n Y D β
  unfold almostStaticScalarCoefficient
  positivity

/-- The single threshold is selected after all cutoff-independent budgets
and the good-time cutoff, and before any flow, points, or comparison time. -/
def twoPoleAlmostStaticThreshold (n : ℕ) (Y D β ε : ℝ) : ℝ :=
  let C := almostStaticScalarCoefficient n Y D β
  let θ := almostStaticGoodTimeCutoff C ε
  min (initialCrossPotentialThreshold n Y D β)
    (min (crossPoleTransferThreshold n Y D β θ)
      (min (almostStaticGoodTimeThreshold n Y C ε)
        (crossScalarErrorThreshold n (initialCrossEntropyBound n Y D β)
          (crossPoleSolitonBand β) (crossPoleTransferBound n Y D β θ) θ)))

theorem twoPoleAlmostStaticThreshold_pos (n : ℕ) (Y D : ℝ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) : 0 < twoPoleAlmostStaticThreshold n Y D β ε := by
  let C := almostStaticScalarCoefficient n Y D β
  let θ := almostStaticGoodTimeCutoff C ε
  have hθ := (almostStaticGoodTimeCutoff_spec C hε).1
  exact lt_min (initialCrossPotentialThreshold_pos_le n Y D hβ).1
    (lt_min (crossPoleTransferThreshold_pos_le n Y D hβ hθ).1
      (lt_min (almostStaticGoodTimeThreshold_pos_le n Y C hε).1
        (crossScalarErrorThreshold_spec n (initialCrossEntropyBound n Y D β)
          (crossPoleTransferBound n Y D β θ) (crossPoleSolitonBand_spec hβ).1.1 hθ).1))

/-- Projection of the single threshold to its four proof obligations. -/
theorem twoPoleAlmostStaticThreshold_le (n : ℕ) (Y D β ε : ℝ) :
    let C := almostStaticScalarCoefficient n Y D β
    let θ := almostStaticGoodTimeCutoff C ε
    twoPoleAlmostStaticThreshold n Y D β ε ≤ initialCrossPotentialThreshold n Y D β ∧
    twoPoleAlmostStaticThreshold n Y D β ε ≤ crossPoleTransferThreshold n Y D β θ ∧
    twoPoleAlmostStaticThreshold n Y D β ε ≤ almostStaticGoodTimeThreshold n Y C ε ∧
    twoPoleAlmostStaticThreshold n Y D β ε ≤
      crossScalarErrorThreshold n (initialCrossEntropyBound n Y D β)
        (crossPoleSolitonBand β) (crossPoleTransferBound n Y D β θ) θ := by
  refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩

end RicciFlow.Bamler.Structure
