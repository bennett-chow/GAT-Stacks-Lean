/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeMaps
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimePoint

/-! # The whole-sequence principle for glued maps tied to the convergence, over four children

`limitRowSpacetimeWholeSequence'_of_children` proves the frozen
`LimitRowSpacetimeWholeSequenceStatement' E` over

* `LimitRowAlongWholeTestsJointMetricStatement E` and `LimitRowAlongWholeTestsSliceStatement E`
  (proved as `limitRowAlongWholeTestsJointMetric` and `limitRowAlongWholeTestsSlice`, in modules
  whose import closures contain `Box210`, `NashTransfer` and `StarCover` modules, hence binders
  here);
* `LimitRowWholePrimeOnePointTestsStatement E` and `LimitRowWholePrimeDenseStatement E`
  (`LimitRowSpacetimeWholeSequencePrimePoint.lean`).

The closure of this file contains no `NashTransfer`, `Cor172Chain`, `ConeLimitCentred`, `Box210`
or `StarCover` module.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The whole-sequence principle for glued maps tied to the convergence**, over the joint
metric and slice children of the countable determination and the one-point and dense children
of the point clause. -/
theorem limitRowSpacetimeWholeSequence'_of_children
    (hjm : LimitRowAlongWholeTestsJointMetricStatement.{u} E)
    (hsl : LimitRowAlongWholeTestsSliceStatement.{u} E)
    (hone : LimitRowWholePrimeOnePointTestsStatement.{u} E)
    (hdense : LimitRowWholePrimeDenseStatement.{u} E) :
    LimitRowSpacetimeWholeSequenceStatement'.{u} E :=
  limitRowSpacetimeWholeSequence'_of_tests (limitRowWholePrimeMapsTests_of_children hjm hsl)
    (limitRowWholePrimePointTests_of_children hone hdense)

end RicciFlow.Bamler.Structure
