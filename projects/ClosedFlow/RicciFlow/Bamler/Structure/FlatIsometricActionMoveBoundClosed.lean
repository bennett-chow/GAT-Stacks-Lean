/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatIsometricActionOrbitProof
import RicciFlow.Bamler.Structure.FlatIsometricChartChildren
import RicciFlow.Bamler.Structure.FlatKillingFieldGrowthProof
import RicciFlow.Bamler.Structure.LocalMazurUlamProof
import RicciFlow.Bamler.Structure.FlatIsometricActionMoveBoundChildren
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactLeaves

/-! # (β1a) the flat isometric action move bound, closed

Bamler III, arXiv:2009.03243v2 (route α3b′). All children of (β1a) are proved:
`flatChartDistance` (local Riemann theorem), `localMazurUlam`, the orbit differentiability and
velocity smoothness over them (Lane C), and the Killing growth over `flatChartDistance`. Hence
`FlatIsometricActionMoveBoundStatement` and the window fibre compactness (α3b′)
`CentredLimitWindowFiberCompactStatement'` hold with no hypotheses. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **(β1a-1) The generator, proved.** -/
theorem flatIsometricActionGenerator : FlatIsometricActionGeneratorStatement.{u} :=
  flatIsometricActionGenerator_of_children
    (flatIsometricActionOrbitDifferentiable_of_flatChart_mazurUlam flatChartDistance
      localMazurUlam)
    (flatIsometricActionVelocitySmooth_of_flatChart_mazurUlam flatChartDistance localMazurUlam)

/-- **(β1a-2) The Killing growth, proved.** -/
theorem flatKillingActionGrowth : FlatKillingActionGrowthStatement.{u} :=
  flatKillingActionGrowth_of_flatChartDistance flatChartDistance

/-- **(β1a) The move bound, proved.** -/
theorem flatIsometricActionMoveBound : FlatIsometricActionMoveBoundStatement.{u} :=
  flatIsometricActionMoveBound_of_children flatIsometricActionGenerator flatKillingActionGrowth

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(α3b′) The window fibre compactness, proved.** -/
theorem centredLimitWindowFiberCompact' : CentredLimitWindowFiberCompactStatement'.{u} E :=
  centredLimitWindowFiberCompact'_of_moveBound flatIsometricActionMoveBound

end RicciFlow.Bamler.Structure
