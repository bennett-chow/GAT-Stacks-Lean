/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ShortHeatOverlap

/-! # A positive threshold for the assembled short-step estimate -/

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- A threshold chosen from the proved vanishing modulus. It depends
only on the displayed dimensionless data, before the flow and radius. -/
def shortDistanceExpansionThreshold (n : ℕ) (Y η A Lerr : ℝ) (D L : ℝ≥0) : ℝ :=
  if hη : 0 < η then
    Classical.choose (exists_selfsimilarHeatOverlapError_threshold n Y η η A Lerr
      (selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1)))
      (shortHeatSecondKernelCoefficient n Y η D L) (shortHeatOverlapLower n Y η A D L)
      hη (shortHeatOverlapLower_pos n Y η A D L))
  else 0

/-- The selected threshold is positive, fits the enlarged band, and
controls the exact numerical loss used by the assembled geometric theorem. -/
theorem shortDistanceExpansionThreshold_spec (n : ℕ) (Y A Lerr : ℝ) {η : ℝ}
    (hη : 0 < η) (D L : ℝ≥0) :
    0 < shortDistanceExpansionThreshold n Y η A Lerr D L ∧
      shortDistanceExpansionThreshold n Y η A Lerr D L ≤ η / 2 ∧
      ∀ δ ∈ Ioc (0 : ℝ) (shortDistanceExpansionThreshold n Y η A Lerr D L),
        selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1)) *
          shortHeatSecondKernelCoefficient n Y η D L *
            selfsimilarHeatOverlapError n Y η η A Lerr δ ≤
              shortHeatOverlapLower n Y η A D L / 2 := by
  simpa only [shortDistanceExpansionThreshold, dite_eq_left hη] using
    Classical.choose_spec (exists_selfsimilarHeatOverlapError_threshold n Y η η A Lerr
      (selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1)))
      (shortHeatSecondKernelCoefficient n Y η D L) (shortHeatOverlapLower n Y η A D L)
      hη (shortHeatOverlapLower_pos n Y η A D L))

end RicciFlow.Bamler.Structure
