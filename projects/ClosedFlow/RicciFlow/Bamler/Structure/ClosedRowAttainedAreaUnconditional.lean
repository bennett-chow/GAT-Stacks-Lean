/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMass
import RicciFlow.Bamler.Structure.ClosedRowWeightedPushforwardDerivative
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfNormalizedRows

/-! # Unconditional attained area

Bamler III, arXiv:2009.03243v2, Proposition 17.3, disk-free stopping-test selector.
The weighted-pushforward integration by parts closes the kernel-mass conversion,
and with the proved central mass on the Proposition 17.3 rows the attained area is
bounded below on a tail with no further hypothesis.
-/
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Attained area from central kernel mass**, unconditionally. -/
theorem closedRowAttainedAreaOfKernelMass : ClosedRowAttainedAreaOfKernelMassStatement.{u, uE} :=
  closedRowAttainedAreaOfKernelMass_of_ibp closedRowWeightedPushforwardDerivative

/-- **Attained area on the Proposition 17.3 rows** (`NormalizedTwoSplitRows`), unconditionally. -/
theorem closedRowAttainedAreaOfNormalizedRows :
    ClosedRowAttainedAreaOfNormalizedRowsStatement.{u, uE} :=
  closedRowAttainedAreaOfNormalizedRows_of_kernelMass closedRowAttainedAreaOfKernelMass

end RicciFlow.Bamler.Structure
