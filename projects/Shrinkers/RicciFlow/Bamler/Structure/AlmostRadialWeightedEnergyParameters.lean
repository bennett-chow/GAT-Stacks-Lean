/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedPotentialMoments
import RicciFlow.Bamler.Structure.SelfsimilarInnerSlab
import RicciFlow.Bamler.Structure.AlmostRadialFullDimensionParameters

/-! # Common parameters for weighted radial energy smallness

Uniform doubled-weight gradient and absolute-potential energies give one
majorant. Its constant is chosen before geometry, coordinates and radius.
-/

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Bamler.Structure

/-- Radius-normalized majorant for Qq+4|q| with doubled exponential weight. -/
def almostRadialWeightedEnergyBound (n : ℕ) (Y ε : ℝ) : ℝ :=
  (32 * selfsimilarWeightedEnergyBound n Y ε +
    448 * (n : ℝ) ^ 2 * Real.sqrt (Real.exp (11 * (n : ℝ))) +
    4 * (4 * weightedPotentialMomentBound n Y 1 +
      2 * (n : ℝ) * Real.exp ((n : ℝ) + 1) +
      12 * (n : ℝ) * Real.sqrt (Real.exp ((n : ℝ) + 1)))) / ε ^ 2

theorem almostRadialWeightedEnergyBound_nonneg (n : ℕ) (Y ε : ℝ) :
    0 ≤ almostRadialWeightedEnergyBound n Y ε := by
  have hC := selfsimilarWeightedEnergyBound_nonneg n Y ε
  have hP := weightedPotentialMomentBound_nonneg n Y 1
  unfold almostRadialWeightedEnergyBound
  positivity

/-- Accuracy at which the accepted unweighted estimates feed interpolation. -/
def almostRadialWeightedEnergyTolerance (n : ℕ) (Y ε : ℝ) : ℝ :=
  min ε (ε ^ 2 / (almostRadialWeightedEnergyBound n Y ε + 1))

theorem almostRadialWeightedEnergyTolerance_spec (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialWeightedEnergyTolerance n Y ε ∧
      almostRadialWeightedEnergyTolerance n Y ε ≤ ε ∧
      Real.sqrt (almostRadialWeightedEnergyTolerance n Y ε) *
        Real.sqrt (almostRadialWeightedEnergyBound n Y ε) ≤ ε := by
  let C := almostRadialWeightedEnergyBound n Y ε
  let η := almostRadialWeightedEnergyTolerance n Y ε
  have hC : 0 ≤ C := almostRadialWeightedEnergyBound_nonneg n Y ε
  have hd : 0 < C + 1 := by linarith only [hC]
  have hη : 0 < η := lt_min hε (div_pos (sq_pos_of_pos hε) hd)
  have hηε : η ≤ ε := min_le_left _ _
  have hb : η * (C + 1) ≤ ε ^ 2 := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hp : η * C ≤ ε ^ 2 := by nlinarith only [hb, hη]
  refine ⟨hη, hηε, ?_⟩
  change Real.sqrt η * Real.sqrt C ≤ ε
  rw [← Real.sqrt_mul hη.le]
  exact (Real.sqrt_le_sqrt hp).trans_eq (Real.sqrt_sq hε.le)

/-- One threshold for the third and full-dimensional fifth weighted estimates. -/
def almostRadialWeightedEnergyThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (min (weakSplittingDimensionThreshold n) ((min ε (1 / 8)) ^ 2 / 2))
    (min (almostRadialEnergyThreshold n Y (almostRadialWeightedEnergyTolerance n Y ε))
      (almostRadialFullDimensionThreshold n Y (almostRadialWeightedEnergyTolerance n Y ε)))

theorem almostRadialWeightedEnergyThreshold_spec (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialWeightedEnergyThreshold n Y ε ∧
      almostRadialWeightedEnergyThreshold n Y ε ≤ weakSplittingDimensionThreshold n ∧
      almostRadialWeightedEnergyThreshold n Y ε ≤ (min ε (1 / 8)) ^ 2 / 2 ∧
      almostRadialWeightedEnergyThreshold n Y ε ≤
        almostRadialEnergyThreshold n Y (almostRadialWeightedEnergyTolerance n Y ε) ∧
      almostRadialWeightedEnergyThreshold n Y ε ≤
        almostRadialFullDimensionThreshold n Y (almostRadialWeightedEnergyTolerance n Y ε) := by
  have hη := (almostRadialWeightedEnergyTolerance_spec n Y hε).1
  refine ⟨lt_min (lt_min (weakSplittingDimensionThreshold_spec n).1 (by positivity))
    (lt_min (almostRadialEnergyThreshold_spec n Y hη).1
      (almostRadialFullDimensionThreshold_spec n Y hη).1), ?_, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

end RicciFlow.Bamler.Structure
