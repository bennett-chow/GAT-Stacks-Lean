/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CrossPoleTransferConstants

/-! # A cross-pole transfer threshold for a longer backward interval -/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- The earlier part of the band uses the selfsimilar entropy bound with
parameter `Y+1`. The extra cap controls the normalized scalar lower bound
over a backward interval of length `L`. -/
def crossPoleLongTransferThreshold (n : ℕ) (Y D β θ L : ℝ) : ℝ :=
  min (crossPoleTransferThreshold n (Y + 1) D β θ) (1 / (1 + |L|))

/-- Every positive terminal cutoff and transport-gap parameter gives a
positive threshold, for any proposed interval length. -/
theorem crossPoleLongTransferThreshold_pos
    (n : ℕ) (Y D L : ℝ) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ) :
    0 < crossPoleLongTransferThreshold n Y D β θ L := by
  have hp := (crossPoleTransferThreshold_pos_le n (Y + 1) D hβ hθ).1
  unfold crossPoleLongTransferThreshold
  positivity

end RicciFlow.Bamler.Structure
