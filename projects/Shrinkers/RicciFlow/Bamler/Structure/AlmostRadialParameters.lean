/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialWeightedHessianParameters
import RicciFlow.Bamler.Structure.AlmostRadialExponentialPairings
import RicciFlow.Bamler.Structure.AlmostRadialWeightedEnergyParameters
import RicciFlow.Bamler.Structure.AlmostRadialWeightedTimeParameters

/-! # One uniform threshold for the almost-radial estimates

The smaller band accuracy min(epsilon,epsilon^-1,1/2) handles every positive target
tolerance. All choices precede the flow, pole, coordinates, radius and exponent.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- A common dimension/entropy/tolerance threshold for all radial clauses. -/
def almostRadialThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  let η := min (min ε ε⁻¹) (1 / 2)
  min (almostRadialWeightedHessianThreshold n Y η)
    (min (almostRadialExponentialPairingThreshold n (η / ((n : ℝ) + 1)))
      (min (almostRadialWeightedEnergyThreshold n Y η)
        (almostRadialWeightedTimeThreshold n Y η)))

/-- The common threshold is positive and lies below every required producer cap. -/
theorem almostRadialThreshold_spec (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let η := min (min ε ε⁻¹) (1 / 2)
    0 < almostRadialThreshold n Y ε ∧
      almostRadialThreshold n Y ε ≤ almostRadialWeightedHessianThreshold n Y η ∧
      almostRadialThreshold n Y ε ≤
        almostRadialExponentialPairingThreshold n (η / ((n : ℝ) + 1)) ∧
      almostRadialThreshold n Y ε ≤ almostRadialWeightedEnergyThreshold n Y η ∧
      almostRadialThreshold n Y ε ≤ almostRadialWeightedTimeThreshold n Y η := by
  have hη : 0 < min (min ε ε⁻¹) (1 / 2) := lt_min (lt_min hε (inv_pos.mpr hε)) (by norm_num)
  have hp : 0 < min (min ε ε⁻¹) (1 / 2) / ((n : ℝ) + 1) := by positivity
  dsimp only [almostRadialThreshold]
  refine ⟨lt_min (almostRadialWeightedHessianThreshold_spec n Y hη).1
    (lt_min (almostRadialExponentialPairingThreshold_spec n hp).1
      (lt_min (almostRadialWeightedEnergyThreshold_spec n Y hη).1
        (almostRadialWeightedTimeThreshold_spec n Y hη).1)),
    min_le_left _ _, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

end RicciFlow.Bamler.Structure
