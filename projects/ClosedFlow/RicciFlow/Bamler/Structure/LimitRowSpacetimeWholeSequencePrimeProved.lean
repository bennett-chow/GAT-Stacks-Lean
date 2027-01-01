/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeClosed
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsJointMetricProof
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsSliceProof
import RicciFlow.Bamler.Structure.LimitRowWholePrimeOnePointProof
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseProof
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseSpatialSliceProof
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseSpatialWorldline
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseTimeProof

/-! # The whole-sequence principle for glued maps tied to the convergence, proved

`limitRowSpacetimeWholeSequence'` proves the frozen `LimitRowSpacetimeWholeSequenceStatement' E`
with no hypotheses, by filling the four children of
`limitRowSpacetimeWholeSequence'_of_children`: the joint metric and slice whole-test children,
the one-point test child, and the dense child (over its spatial slice, spatial worldline and time
children).

The import closure of this file contains the `Box210`, `NashTransfer` and `StarCover` modules
pulled in by the joint metric and slice whole-test proofs; it adds no hypothesis. Consumers
needing a closure free of those modules can use `limitRowSpacetimeWholeSequence'_of_children`
over the two whole-test statements.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The dense child of the point clause, proved.** -/
theorem limitRowWholePrimeDense : LimitRowWholePrimeDenseStatement.{u} E :=
  limitRowWholePrimeDense_of_children
    (limitRowWholePrimeDenseSpatial_of_children limitRowWholePrimeDenseSpatialSlice
      limitRowWholePrimeDenseSpatialWorldline)
    limitRowWholePrimeDenseTime

/-- **The whole-sequence principle for glued maps tied to the convergence**, proved. -/
theorem limitRowSpacetimeWholeSequence' : LimitRowSpacetimeWholeSequenceStatement'.{u} E :=
  limitRowSpacetimeWholeSequence'_of_children limitRowAlongWholeTestsJointMetric
    limitRowAlongWholeTestsSlice limitRowWholePrimeOnePointTests limitRowWholePrimeDense

end RicciFlow.Bamler.Structure
