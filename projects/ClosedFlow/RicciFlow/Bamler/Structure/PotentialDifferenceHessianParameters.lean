/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialDifferenceParameters
import RicciFlow.Bamler.Structure.WeightedTensorSoliton

/-! # The vanishing soliton part of the two-pole Hessian estimate -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- The uniform tensor-defect contribution, excluding the squared-gap
Ricci remainder that requires the small-gap/almost-static argument. -/
def potentialDifferenceHessianError (n : ℕ) (Y D β θ L δ : ℝ) : ℝ :=
  4 * (crossPoleTransferBound n (Y + 1) D β θ * (L + β⁻¹) + L) *
    weightedTensorSolitonError n Y (twoPoleInnerBand θ L β⁻¹) δ

theorem tendsto_potentialDifferenceHessianError_zero (n : ℕ) (Y D β θ L : ℝ) :
    Tendsto (potentialDifferenceHessianError n Y D β θ L) (𝓝 0) (𝓝 0) := by
  change Tendsto (fun δ =>
    4 * (crossPoleTransferBound n (Y + 1) D β θ * (L + β⁻¹) + L) *
      weightedTensorSolitonError n Y (twoPoleInnerBand θ L β⁻¹) δ) (𝓝 0) (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_weightedTensorSolitonError_zero n Y (twoPoleInnerBand θ L β⁻¹)).const_mul
      (4 * (crossPoleTransferBound n (Y + 1) D β θ * (L + β⁻¹) + L))

end RicciFlow.Bamler.Structure
