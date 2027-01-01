/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartsControlledChartProof
import RicciFlow.Bamler.Structure.ChartsScalarVanishProof
import RicciFlow.Bamler.Structure.CentredFlatCoreProof

/-!
# The chart initial geometry, closed, and the past fiber limit over the flat core alone

`ChartsInitialGeometryStatement` holds outright: `chartsInitialGeometry_of_scalarVanish` closes it
over the scalar child, which `chartsScalarVanish` proves (the controlled-chart child is the
`η < 1` sibling, proved in `ChartsControlledChartProof`). With `flatFourModelStatement`, the
past fiber limit statements now rest on `CentredFlatCoreStatement` alone.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart initial geometry, with no open hypotheses. -/
theorem chartsInitialGeometry : ChartsInitialGeometryStatement.{u} E :=
  chartsInitialGeometry_of_scalarVanish chartsScalarVanish

/-- `CentredSplitStaticPastFiberLimitStatement''` over the flat core alone. -/
theorem centredSplitStaticPastFiberLimit''_of_flatCore
    (hCore : CentredFlatCoreStatement.{u} E) :
    CentredSplitStaticPastFiberLimitStatement''.{u} E :=
  centredSplitStaticPastFiberLimit''_of_core hCore flatFourModelStatement chartsInitialGeometry

/-- `CentredSplitStaticPastFiberLimitStatement` over the flat core alone. -/
theorem centredSplitStaticPastFiberLimit_of_flatCore
    (hCore : CentredFlatCoreStatement.{u} E) :
    CentredSplitStaticPastFiberLimitStatement.{u} E :=
  centredSplitStaticPastFiberLimit_of_core hCore flatFourModelStatement chartsInitialGeometry

end RicciFlow.Bamler.Structure
