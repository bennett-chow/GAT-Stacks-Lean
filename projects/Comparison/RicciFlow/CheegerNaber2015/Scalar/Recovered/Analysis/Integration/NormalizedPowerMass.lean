/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact algebra for volume-normalized power masses. -/
namespace Real
/-- The usual volume factor in a Sobolev estimate is precisely the one
needed for normalized power masses. -/
theorem div_rpow_le_of_volume_factor {X Y V C q : ℝ}
    (hX : 0 ≤ X) (hV : 0 < V)
    (h : X ^ q ≤ C * V ^ (q - 1) * Y) :
    (X / V) ^ q ≤ C * (Y / V) := by
  rw [div_rpow hX hV.le]
  apply (div_le_iff₀ (rpow_pos_of_pos hV q)).mpr
  have he : C * (Y / V) * V ^ q = C * V ^ (q - 1) * Y := by
    rw [rpow_sub hV, rpow_one]
    ring
  rw [he]
  exact h
end Real
