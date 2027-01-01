/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TwoPoleInnerBand
import RicciFlow.Bamler.Structure.CrossPoleLongTransferConstants
import RicciFlow.Bamler.Structure.WeightedScalarSoliton

/-! # Uniform parameters for the actual potential-difference heat error -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- The threshold enforces both actual measure transfer and the two inner
selfsimilarity bands. It depends only on the recorded numerical parameters. -/
def potentialDifferenceTransferThreshold (n : ℕ) (Y D β θ L : ℝ) : ℝ :=
  min (crossPoleLongTransferThreshold n Y D β θ L) (twoPoleInnerBand θ L β⁻¹ / 2)

theorem potentialDifferenceTransferThreshold_pos
    (n : ℕ) (Y D L : ℝ) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    0 < potentialDifferenceTransferThreshold n Y D β θ L :=
  lt_min (crossPoleLongTransferThreshold_pos n Y D L hβ hθ)
    (half_pos (twoPoleInnerBand_spec hθ L β⁻¹).1.1)

/-- The time-integrated ordinary heat-residual error at unit radius. -/
def potentialDifferenceHeatError (n : ℕ) (Y D β θ L δ : ℝ) : ℝ :=
  (crossPoleTransferBound n (Y + 1) D β θ + 1) * (L - θ) *
    weightedScalarSolitonError n Y δ

theorem tendsto_potentialDifferenceHeatError_zero (n : ℕ) (Y D β θ L : ℝ) :
    Tendsto (potentialDifferenceHeatError n Y D β θ L) (𝓝 0) (𝓝 0) := by
  change Tendsto (fun δ =>
    (crossPoleTransferBound n (Y + 1) D β θ + 1) * (L - θ) *
      weightedScalarSolitonError n Y δ) (𝓝 0) (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_weightedScalarSolitonError_zero n Y).const_mul
      ((crossPoleTransferBound n (Y + 1) D β θ + 1) * (L - θ))

end RicciFlow.Bamler.Structure
