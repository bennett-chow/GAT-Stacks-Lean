/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceAlongProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowGluePotentialProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceDensityMassProof

/-! # The subsequential bad-row slice convergence, proved

`CodimTwoBadRowSliceConvergenceAlongStatement E n` (the input of the cone data) over its two
children, both proved: the potential limit along any subsequence
(`codimTwoBadRowGluePotentialAlong`) and the finite slice mass (`codimTwoBadRowSliceMassAlong`).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The subsequential bad-row slice convergence, proved.** -/
theorem codimTwoBadRowSliceConvergenceAlong {n : ℕ} :
    CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n :=
  codimTwoBadRowSliceConvergenceAlong_of_children codimTwoBadRowGluePotentialAlong
    codimTwoBadRowSliceMassAlong

end RicciFlow.Bamler.Structure
