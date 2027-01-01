/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreChartSurvival
import RicciFlow.Bamler.Structure.CentredLimitSmoothNbhdProof
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalClosed
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorCentreChart

/-! # The centre chart and the centred base kernel floor, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 17.1, children `hchart` and
`hD`. `centredLimitCentreChart_of_survival` reduces the centre chart to Lane C's backward
smooth neighbourhood (`centredLimitSmoothNbhd`) and centre forward survival
(`centredLimitCentreForwardSurvival`). Both are now proved with no hypotheses, so the centre
chart is too. Lane B's `centredBaseKernelFloor_of_centreChart` then gives the kernel floor. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The centre chart (`hchart`), proved.** -/
theorem centredLimitCentreChart : CentredLimitCentreChartStatement.{u} E :=
  centredLimitCentreChart_of_survival centredLimitSmoothNbhd centredLimitCentreForwardSurvival

/-- **The centred base kernel floor (`hD`), proved.** -/
theorem centredBaseKernelFloor : CentredBaseKernelFloorStatement.{u} E :=
  centredBaseKernelFloor_of_centreChart centredLimitCentreChart

end RicciFlow.Bamler.Structure
