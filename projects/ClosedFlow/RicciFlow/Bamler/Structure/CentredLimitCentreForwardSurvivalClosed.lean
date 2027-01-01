/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalTransport
import RicciFlow.Bamler.Structure.CentredLimitForwardDeathDensityProof
import RicciFlow.Bamler.Structure.CentredLimitComponentOpenClosedProof

/-! # Centre forward survival, closed; P2 over 7a-4 alone

Bamler III, `RF-30-arxiv-2.tex`, l.7112–7118 and l.7139–7142.

* `centredLimitCentreForwardSurvival`: the frozen `CentredLimitCentreForwardSurvivalStatement`
  holds with no hypotheses, from the proved death child `centredLimitForwardDeathDensity`
  (Theorem 9.24(b)) and the proved survivor transport.
* `centredLimitComponentForwardSurvival_of_floor`: P2
  (`CentredLimitComponentForwardSurvivalStatement`) over Lane A's 7a-4 alone, with the proved
  open-closed child `centredLimitComponentOpenClosed`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Centre forward survival, proved** (no hypotheses). -/
theorem centredLimitCentreForwardSurvival : CentredLimitCentreForwardSurvivalStatement.{u} E :=
  centredLimitCentreForwardSurvival_of_deathDensity centredLimitForwardDeathDensity

/-- **P2 over Lane A's 7a-4 alone.** -/
theorem centredLimitComponentForwardSurvival_of_floor
    (hfloor : CentredLimitFiberFloorLimitStatement.{u} E) :
    CentredLimitComponentForwardSurvivalStatement.{u} E :=
  centredLimitComponentForwardSurvival_of_centre hfloor centredLimitCentreForwardSurvival
    centredLimitComponentOpenClosed

end RicciFlow.Bamler.Structure
