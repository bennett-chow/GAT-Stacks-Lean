/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowGlueMassBoundProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeProved

/-! # The bad-row slice convergence (tail), proved

All four children of `codimTwoBadRowSliceConvergenceTail_of_children` are proved: B's
`limitRowSpacetimeWholeSequence'`, `limitRowConvergentPointFloor`,
`codimTwoBadRowGluePotential` and `codimTwoBadRowGlueMass` (over the proved
`codimTwoBadRowGlueMassBound`). So the slice tail, the density capture and the regular slice at
an age hold with no hypotheses. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The bad-row slice convergence along the tail, proved.** -/
theorem codimTwoBadRowSliceConvergenceTail {n : ℕ} :
    CodimTwoBadRowSliceConvergenceTailStatement.{u} E n :=
  codimTwoBadRowSliceConvergenceTail_of_children limitRowSpacetimeWholeSequence'
    limitRowConvergentPointFloor codimTwoBadRowGluePotential codimTwoBadRowGlueMass

/-- **The regular-slice density capture at an age, proved.** -/
theorem codimTwoRegularSliceDensityCaptureAtAge {n : ℕ} :
    CodimTwoRegularSliceDensityCaptureAtAgeStatement.{u} E n :=
  codimTwoRegularSliceDensityCaptureAtAge_of_tailChildren limitRowSpacetimeWholeSequence'
    limitRowConvergentPointFloor codimTwoBadRowGluePotential codimTwoBadRowGlueMass

/-- **The regular slice at an age, proved.** -/
theorem codimTwoRegularSliceAtAge {n : ℕ} : CodimTwoRegularSliceAtAgeStatement.{u} E n :=
  codimTwoRegularSliceAtAge_of_whole limitRowSpacetimeWholeSequence'

end RicciFlow.Bamler.Structure
