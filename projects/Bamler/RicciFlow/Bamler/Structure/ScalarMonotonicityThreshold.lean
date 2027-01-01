/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarSolitonMonotonicity

/-! # A vanishing modulus and positive scalar almost-monotonicity threshold -/

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- The error after choosing the Young coefficient `sqrt δ`. -/
def scalarAlmostMonotonicityError (n : ℕ) (Y ε δ : ℝ) : ℝ :=
  Real.sqrt δ * (scalarSolitonEnergyConstant n Y ε + 3) +
    scalarSolitonPotentialConstant n Y * ε⁻¹ * weightedScalarTraceSolitonError n Y ε δ

theorem tendsto_scalarAlmostMonotonicityError_zero (n : ℕ) (Y ε : ℝ) :
    Filter.Tendsto (scalarAlmostMonotonicityError n Y ε) (𝓝 0) (𝓝 0) := by
  have hh := ((Real.continuous_sqrt.tendsto 0).mul_const
    (scalarSolitonEnergyConstant n Y ε + 3)).add
      ((tendsto_weightedScalarTraceSolitonError_zero n Y ε).const_mul
        (scalarSolitonPotentialConstant n Y * ε⁻¹))
  change Filter.Tendsto (fun δ => Real.sqrt δ * (scalarSolitonEnergyConstant n Y ε + 3) +
    scalarSolitonPotentialConstant n Y * ε⁻¹ * weightedScalarTraceSolitonError n Y ε δ) (𝓝 0) (𝓝 0)
  simpa only [Real.sqrt_zero, zero_mul, mul_zero, add_zero] using hh

/-- An explicit positive threshold, fixed before the manifold and flow,
controlling the square-root and fourth-root contributions. -/
def scalarAlmostMonotonicityThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  let κ := scalarSolitonPotentialConstant n Y
  let A := scalarSolitonEnergyConstant n Y ε + 3 + κ * ε⁻¹ ^ 2 *
    Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) + Y * Real.exp (11 * (n : ℝ)))
  let B := 2 * κ * |ε⁻¹| * weightedTraceSolitonConstant n Y ε
  min (ε / 2) (min ((ε / (2 * (A + 1))) ^ 2) ((ε / (2 * (B + 1))) ^ 4))

theorem scalarAlmostMonotonicityThreshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < scalarAlmostMonotonicityThreshold n Y ε := by
  have hκ := scalarSolitonPotentialConstant_nonneg n Y
  have hA := scalarSolitonEnergyConstant_nonneg n Y ε
  have hB := (weightedTraceSolitonConstant_pos n Y ε).le
  unfold scalarAlmostMonotonicityThreshold
  positivity

theorem scalarAlmostMonotonicityError_le_of_le_threshold
    (n : ℕ) (Y : ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hsmall : δ ≤ scalarAlmostMonotonicityThreshold n Y ε) :
    scalarAlmostMonotonicityError n Y ε δ ≤ ε := by
  let κ := scalarSolitonPotentialConstant n Y
  let C := Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) + Y * Real.exp (11 * (n : ℝ)))
  let A := scalarSolitonEnergyConstant n Y ε + 3 + κ * ε⁻¹ ^ 2 * C
  let B := 2 * κ * |ε⁻¹| * weightedTraceSolitonConstant n Y ε
  have hκ : 0 ≤ κ := scalarSolitonPotentialConstant_nonneg n Y
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hA0 := scalarSolitonEnergyConstant_nonneg n Y ε
  have hB0 := (weightedTraceSolitonConstant_pos n Y ε).le
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have h2A : 0 < 2 * (A + 1) := by positivity
  have h2B : 0 < 2 * (B + 1) := by positivity
  have hs : δ ≤ min ((ε / (2 * (A + 1))) ^ 2) ((ε / (2 * (B + 1))) ^ 4) :=
    hsmall.trans (min_le_right _ _)
  have hroot := Real.sqrt_le_sqrt (hs.trans (min_le_left _ _))
  rw [Real.sqrt_sq (div_nonneg hε.le h2A.le)] at hroot
  have hp := (le_div_iff₀ h2A).mp hroot
  have hfirst : Real.sqrt δ * A ≤ ε / 2 := by
    nlinarith only [hp, Real.sqrt_nonneg δ]
  have hroot2 : Real.sqrt δ ≤ (ε / (2 * (B + 1))) ^ 2 := by
    have hh := Real.sqrt_le_sqrt (hs.trans (min_le_right _ _))
    rw [show (ε / (2 * (B + 1))) ^ 4 = ((ε / (2 * (B + 1))) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at hh
    exact hh
  have hroot4 := Real.sqrt_le_sqrt hroot2
  rw [Real.sqrt_sq (div_nonneg hε.le h2B.le)] at hroot4
  have hp4 := (le_div_iff₀ h2B).mp hroot4
  have hsecond : Real.sqrt (Real.sqrt δ) * B ≤ ε / 2 := by
    nlinarith only [hp4, Real.sqrt_nonneg (Real.sqrt δ)]
  have he : scalarAlmostMonotonicityError n Y ε δ =
      Real.sqrt δ * A + Real.sqrt (Real.sqrt δ) * B := by
    dsimp only [scalarAlmostMonotonicityError, weightedScalarTraceSolitonError,
      weightedScalarSolitonError, weightedTraceSolitonError, A, B, C, κ]
    rw [abs_of_nonneg (inv_nonneg.mpr hε.le)]
    ring
  rw [he]
  linarith only [hfirst, hsecond]

end RicciFlow.Bamler.Structure
