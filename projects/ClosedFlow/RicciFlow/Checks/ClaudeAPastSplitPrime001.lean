/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingPrime
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitCurrentLeavesV3

/-! Axiom audit (Claude A): the primed past splitting `CentredLimitPastSplittingStatement'`,
its proof over the kernel floor, the forgetful lemma, the re-split of child 7a-2(i), the public
point-tie helpers, and the hLim v3 consumer. -/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms centredPoleCoords
#print axioms SliceConvergence.CoordinateLimit.tendsto_at
#print axioms CentredPastRows.coordinateLimit_baseSlice_iff
#print axioms centredLimitPastSplitting'_of_kernelFloor
#print axioms centredLimitPastSplitting_of_prime
#print axioms centredLimitPastSplitting_of_kernelFloor_prime
#print axioms CentredLimitSplitTie.pointTie
#print axioms CentredLimitPointTie.eq_of_coordinateLimit
#print axioms CentredLimitPointTie.toAt
#print axioms CentredLimitPointTieAt.eq_of_coordinateLimit
#print axioms centredLimitTieSpaceTime_of_prime
#print axioms centredLimitTieSpaceTime_of_kernelFloor
#print axioms centredSplitStaticEntropyLimit_of_currentLeaves_v3

/-- Consumer check: `hLim` v3's kernel-floor leaf feeds the frozen past splitting through the
primed statement and the forgetful lemma. -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hD : CentredBaseKernelFloorStatement.{0} E) : CentredLimitPastSplittingStatement.{0} E :=
  centredLimitPastSplitting_of_prime (centredLimitPastSplitting'_of_kernelFloor hD)
