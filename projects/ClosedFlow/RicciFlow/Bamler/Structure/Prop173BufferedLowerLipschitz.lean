/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Calculus.BufferedLowerLipschitz
import RicciFlow.Bamler.Structure.Prop173ConeFloorChords

/-! # The Euclidean buffered lower Lipschitz bound for Proposition 17.3

Proves the frozen child `EuclideanBufferedLowerLipschitzStatement` of
`RicciFlow.Bamler.Structure.Prop173ConeFloorChords` from the general bound
`RicciFlow.BufferedLowerLipschitz.norm_sub_le_mul_norm_map_sub` in finite-dimensional real
normed spaces (which needs only `r + 2 L² r < R`, implied by `3 L² r < R` and `1 ≤ L`).
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

/-- **The Euclidean buffered lower Lipschitz bound.** -/
theorem euclideanBufferedLowerLipschitz : EuclideanBufferedLowerLipschitzStatement := by
  intro n f U c r R L hU hRU hf hL1 hr hR hDf a ha b hb
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hR' : r + 2 * L ^ 2 * r < R := by nlinarith
  exact RicciFlow.BufferedLowerLipschitz.norm_sub_le_mul_norm_map_sub hU hRU hf hLpos hr hR'
    hDf ha hb

end RicciFlow.Bamler.Structure
