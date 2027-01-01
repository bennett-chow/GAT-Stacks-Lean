/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsProof
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsDensityEqProof
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsJointMetricProof
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsTimeVectorProof
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsDensityJointProof
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsSliceProof

/-!
# Countable determination and the whole-sequence principle, closed

`LimitRowAlongWholeTestsStatement E` holds outright over its five proved children (density
equality and slice from Lane A; joint metric, time vector and joint density from Lane B), and
hence so does `LimitRowSpacetimeWholeSequenceStatement E` (the `hW` input of 9.31-along).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Countable determination of the along-limit**, with no hypotheses. -/
theorem limitRowAlongWholeTests : LimitRowAlongWholeTestsStatement.{u} E :=
  limitRowAlongWholeTests_of_children limitRowAlongWholeTestsDensityEq
    limitRowAlongWholeTestsJointMetric limitRowAlongWholeTestsTimeVector
    limitRowAlongWholeTestsDensityJoint limitRowAlongWholeTestsSlice

/-- **The whole-sequence principle** (`hW`), with no hypotheses. -/
theorem limitRowSpacetimeWholeSequence : LimitRowSpacetimeWholeSequenceStatement.{u} E :=
  limitRowSpacetimeWholeSequence_of_tests limitRowAlongWholeTests

end RicciFlow.Bamler.Structure
