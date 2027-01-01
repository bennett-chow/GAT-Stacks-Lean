/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedScalarSoliton
import RicciFlow.Bamler.Structure.WeightedTraceSoliton

/-! # One explicit threshold for the two remaining scalar soliton identities -/

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- A common modulus for the errors with one or two scalar traces. -/
def weightedScalarTraceSolitonError (n : ℕ) (Y ε δ : ℝ) : ℝ :=
  ε⁻¹ * weightedScalarSolitonError n Y δ + 2 * weightedTraceSolitonError n Y ε δ

theorem tendsto_weightedScalarTraceSolitonError_zero (n : ℕ) (Y ε : ℝ) :
    Filter.Tendsto (weightedScalarTraceSolitonError n Y ε) (𝓝 0) (𝓝 0) := by
  have hh := ((tendsto_weightedScalarSolitonError_zero n Y).const_mul ε⁻¹).add
    ((tendsto_weightedTraceSolitonError_zero n Y ε).const_mul 2)
  change Filter.Tendsto (fun δ => ε⁻¹ * weightedScalarSolitonError n Y δ +
    2 * weightedTraceSolitonError n Y ε δ) (𝓝 0) (𝓝 0)
  simpa only [mul_zero, add_zero] using hh

/-- A positive threshold controls the square-root and fourth-root errors
simultaneously while preserving the required band inclusion. -/
def weightedScalarTraceSolitonThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  min (ε / 2) (min
    ((ε ^ 2 / (2 * (Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) +
      Y * Real.exp (11 * (n : ℝ))) + 1))) ^ 2)
    ((ε / (4 * (weightedTraceSolitonConstant n Y ε + 1))) ^ 4))

theorem weightedScalarTraceSolitonThreshold_pos (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < weightedScalarTraceSolitonThreshold n Y ε := by
  unfold weightedScalarTraceSolitonThreshold
  have hs := Real.sqrt_nonneg (weightedBracketScalarTimeConstant n (Y + 1) +
    Y * Real.exp (11 * (n : ℝ)))
  have ht := weightedTraceSolitonConstant_pos n Y ε
  positivity

/-- Every parameter below the threshold has combined scalar/trace modulus
at most the prescribed tolerance. -/
theorem weightedScalarTraceSolitonError_le_of_le_threshold
    (n : ℕ) (Y : ℝ) {δ ε : ℝ} (hε : 0 < ε)
    (hsmall : δ ≤ weightedScalarTraceSolitonThreshold n Y ε) :
    weightedScalarTraceSolitonError n Y ε δ ≤ ε := by
  let c := Real.sqrt (weightedBracketScalarTimeConstant n (Y + 1) +
    Y * Real.exp (11 * (n : ℝ)))
  let d := weightedTraceSolitonConstant n Y ε
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 < d := weightedTraceSolitonConstant_pos n Y ε
  have h2c : 0 < 2 * (c + 1) := by positivity
  have h4d : 0 < 4 * (d + 1) := by positivity
  have hb := hsmall.trans (min_le_right (ε / 2) _)
  have hsq : δ ≤ (ε ^ 2 / (2 * (c + 1))) ^ 2 := hb.trans (min_le_left _ _)
  have hfour : δ ≤ (ε / (4 * (d + 1))) ^ 4 := hb.trans (min_le_right _ _)
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (div_nonneg (sq_nonneg ε) h2c.le)] at hroot
  have hp := (le_div_iff₀ h2c).mp hroot
  have hfirst : ε⁻¹ * (Real.sqrt δ * c) ≤ ε / 2 := by
    have hh : (Real.sqrt δ * c) / ε ≤ ε / 2 :=
      (div_le_iff₀ hε).mpr (by nlinarith only [hp, Real.sqrt_nonneg δ])
    simpa only [div_eq_inv_mul] using hh
  have hroot2 : Real.sqrt δ ≤ (ε / (4 * (d + 1))) ^ 2 := by
    have hh := Real.sqrt_le_sqrt hfour
    rw [show (ε / (4 * (d + 1))) ^ 4 = ((ε / (4 * (d + 1))) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at hh
    exact hh
  have hroot4 := Real.sqrt_le_sqrt hroot2
  rw [Real.sqrt_sq (div_nonneg hε.le h4d.le)] at hroot4
  have hp4 := (le_div_iff₀ h4d).mp hroot4
  have hsecond : 2 * (Real.sqrt (Real.sqrt δ) * d) ≤ ε / 2 := by
    nlinarith only [hp4, Real.sqrt_nonneg (Real.sqrt δ)]
  change ε⁻¹ * (Real.sqrt δ * c) + 2 * (Real.sqrt (Real.sqrt δ) * d) ≤ ε
  linarith only [hfirst, hsecond]

end RicciFlow.Bamler.Structure
